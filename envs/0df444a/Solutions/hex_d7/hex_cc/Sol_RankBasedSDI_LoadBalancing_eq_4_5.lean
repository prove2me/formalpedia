-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.eq_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:46:27.051612+00:00
-- url     : https://prove2.me/submissions/09584c0e-da0a-470c-bec0-41e934004a84

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_eq_4_5
open RankBasedSDI.LoadBalancing

/-- A Skorokhod path is bounded on every compact interval `[0, t]`. -/
theorem cadlag_bdd (y : ℝ → ℝ) (hy : IsCadlag y) (t : ℝ) :
    ∃ C, ∀ s ∈ Set.Icc 0 t, |y s| ≤ C := by
  refine isCompact_Icc.induction_on (p := fun S => ∃ C, ∀ s ∈ S, |y s| ≤ C) ⟨0, by simp⟩
    (fun S T hST ⟨C, hC⟩ => ⟨C, fun s hs => hC s (hST hs)⟩)
    (fun S T ⟨C1, h1⟩ ⟨C2, h2⟩ => ⟨max C1 C2, fun s hs => hs.elim
      (fun h => (h1 s h).trans (le_max_left _ _)) (fun h => (h2 s h).trans (le_max_right _ _))⟩)
    ?_
  intro x hx
  have hR : ∀ᶠ s in 𝓝[≥] x, |y s| < |y x| + 1 :=
    (hy.1 x hx.1).tendsto.abs.eventually (gt_mem_nhds (by linarith))
  rcases hx.1.lt_or_eq with hx0 | hx0
  · obtain ⟨l, hl⟩ := hy.2 x hx0
    have hL : ∀ᶠ s in 𝓝[<] x, |y s| < |l| + 1 := hl.abs.eventually (gt_mem_nhds (by linarith))
    refine ⟨{s | |y s| ≤ max (|y x| + 1) (|l| + 1)}, ?_, _, fun s hs => hs⟩
    apply mem_nhdsWithin_of_mem_nhds
    rw [← nhdsLT_sup_nhdsGE]
    exact Filter.mem_sup.2 ⟨hL.mono fun s hs => hs.le.trans (le_max_right _ _),
      hR.mono fun s hs => hs.le.trans (le_max_left _ _)⟩
  · subst hx0
    refine ⟨{s | |y s| ≤ |y 0| + 1}, ?_, _, fun s hs => hs⟩
    have : 𝓝[Set.Icc 0 t] (0 : ℝ) ≤ 𝓝[≥] 0 := nhdsWithin_mono _ Set.Icc_subset_Ici_self
    exact this (hR.mono fun s hs => hs.le)

end Aux_RankBasedSDI_eq_4_5

open RankBasedSDI.LoadBalancing Aux_RankBasedSDI_eq_4_5 in
theorem solution (y : ℝ → ℝ) (hy : IsCadlag y) (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 < δ) :
    ENNReal.ofReal (skorokhodReg y t) ≤ supDist (fun s (_ : Fin 1) => y s) (fun _ _ => 0) t ∧
    modulus (fun s (_ : Fin 1) => skorokhodReg y s) t δ ≤
      modulus (fun s (_ : Fin 1) => y s) t δ := by
  have hne : ∀ u : ℝ, 0 ≤ u → ((fun s => max (-y s) 0) '' Set.Icc 0 u).Nonempty :=
    fun u hu => ⟨_, 0, ⟨le_rfl, hu⟩, rfl⟩
  constructor
  · set D := supDist (fun s (_ : Fin 1) => y s) (fun _ _ => 0) t with hD
    rcases eq_or_ne D ⊤ with htop | htop
    · rw [htop]; exact le_top
    · have hb : ∀ s ∈ Set.Icc 0 t, max (-y s) 0 ≤ D.toReal := by
        intro s hs
        have h1 : ENNReal.ofReal |y s| ≤ D := by
          have := le_iSup₂ (f := fun s (_ : s ∈ Set.Icc 0 t) =>
            ENNReal.ofReal (∑ i : Fin 1, |(fun s (_ : Fin 1) => y s) s i -
              (fun _ _ => (0 : ℝ)) s i|)) s hs
          simpa [hD, supDist] using this
        have h2 := (ENNReal.ofReal_le_iff_le_toReal htop).1 h1
        exact (max_le (neg_le_abs _) (abs_nonneg _)).trans h2
      refine (ENNReal.ofReal_le_iff_le_toReal htop).2 ?_
      exact csSup_le (hne t ht) (Set.forall_mem_image.2 hb)
  · set W := modulus (fun s (_ : Fin 1) => y s) t δ with hW
    rcases eq_or_ne W ⊤ with htop | htop
    · rw [htop]; exact le_top
    obtain ⟨C, hC⟩ := cadlag_bdd y hy t
    have hbdd : ∀ u : ℝ, u ≤ t → BddAbove ((fun s => max (-y s) 0) '' Set.Icc 0 u) := by
      intro u hut
      refine ⟨C, Set.forall_mem_image.2 fun s hs => ?_⟩
      exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (hC s ⟨hs.1, hs.2.trans hut⟩)
    have hyW : ∀ r s : ℝ, r ∈ Set.Icc 0 t → s ∈ Set.Icc 0 t → |r - s| ≤ δ →
        |y r - y s| ≤ W.toReal := by
      intro r s hr hs hrs
      have h1 : ENNReal.ofReal |y r - y s| ≤ W := by
        have : ENNReal.ofReal (∑ _i : Fin 1, |y r - y s|) ≤ W := by
          rw [hW]; unfold modulus
          exact le_iSup_of_le r (le_iSup_of_le s (le_iSup_of_le ⟨hr, hs, hrs⟩ le_rfl))
        simpa using this
      exact (ENNReal.ofReal_le_iff_le_toReal htop).1 h1
    have hkey : ∀ s u : ℝ, s ∈ Set.Icc 0 t → u ∈ Set.Icc 0 t → s ≤ u → u - s ≤ δ →
        |skorokhodReg y u - skorokhodReg y s| ≤ W.toReal := by
      intro s u hs hu hsu hus
      have hmono : skorokhodReg y s ≤ skorokhodReg y u :=
        csSup_le_csSup (hbdd u hu.2) (hne s hs.1)
          (Set.image_mono (Set.Icc_subset_Icc le_rfl hsu))
      have hself : max (-y s) 0 ≤ skorokhodReg y s :=
        le_csSup (hbdd s hs.2) ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩
      have hup : skorokhodReg y u ≤ skorokhodReg y s + W.toReal := by
        refine csSup_le (hne u hu.1) (Set.forall_mem_image.2 fun r hr => ?_)
        rcases le_or_gt r s with hrs | hrs
        · have := le_csSup (hbdd s hs.2) ⟨r, ⟨hr.1, hrs⟩, rfl⟩
          change _ ≤ skorokhodReg y s at this
          linarith [ENNReal.toReal_nonneg (a := W)]
        · have hrt : r ∈ Set.Icc 0 t := ⟨hr.1, hr.2.trans hu.2⟩
          have hd : |r - s| ≤ δ := by
            rw [abs_of_pos (by linarith)]; linarith [hr.2]
          have h1 := hyW r s hrt hs hd
          have h2 : max (-y r) 0 ≤ max (-y s) 0 + |y r - y s| := by
            rcases le_total (-y r) 0 with h | h
            · rw [max_eq_right h]; positivity
            · rw [max_eq_left h]
              have := le_max_left (-y s) 0
              have := neg_abs_le (y r - y s)
              linarith
          linarith
      rw [abs_of_nonneg (by linarith)]
      linarith
    refine iSup_le fun u => iSup_le fun s => iSup_le fun h => ?_
    obtain ⟨hu, hs, hus⟩ := h
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    refine (ENNReal.ofReal_le_iff_le_toReal htop).2 ?_
    rcases le_total s u with hsu | hus'
    · exact hkey s u hs hu hsu (by rw [abs_of_nonneg (by linarith)] at hus; exact hus)
    · rw [abs_sub_comm]
      exact hkey u s hu hs hus' (by rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hus; exact hus)
