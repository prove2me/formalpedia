-- Prove2me | solution 1 for Erdos910.Rudin.Plane.subset_arc
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:38:13.586525+00:00
-- url     : https://prove2.me/submissions/2686fb65-caca-4828-9f77-052a293ce59b

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
import Theorems.hex_46.hex_8a.Thm_Erdos910_Rudin_Chains_approx_noInterval
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

theorem InRun.good_left {L m : ℕ} {x x' : ℝ} (h : InRun L m x x') : Good L m x :=
  h.imp And.left And.left

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

end Step

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem approx_succ_subset_orect (s d : ℕ) (h : approx S₀ (s + 1) d ⊆ rect (stages S₀ (s + 1)).L) :
    approx S₀ s (d + 1) ⊆ orect (stages S₀ s).L := by
  obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
  exact (image_mono h).trans hs.mapsTo.image_subset

theorem approx_subset_rect (s d : ℕ) : approx S₀ s d ⊆ rect (stages S₀ s).L := by
  induction d generalizing s with
  | zero => exact subset_rfl
  | succ d ih => exact (approx_succ_subset_orect S₀ s d (ih _)).trans (orect_subset_rect _)

theorem isCompact_approx (s d : ℕ) : IsCompact (approx S₀ s d) := by
  induction d generalizing s with
  | zero => exact isCompact_rect _
  | succ d ih =>
    obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
    exact (ih (s + 1)).image hs.cont

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

theorem isClosed_Islice (s : ℕ) : IsClosed (Islice S₀ s) :=
  isClosed_iInter fun d => (isCompact_approx S₀ s d).isClosed

theorem Islice_noInterval {s : ℕ} {x y₁ y₂ : ℝ} (hx : Good (stages S₀ s).L (stages S₀ s).m x)
    (h : ∀ y ∈ Icc y₁ y₂, (x, y) ∈ Islice S₀ s) : y₂ ≤ y₁ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hlt) (show (1 / 6 : ℝ) < 1 by norm_num)
  have := approx_noInterval S₀ d s x y₁ y₂ hx fun y hy => mem_iInter.1 (h y hy) d
  linarith

end Chains

namespace Chains

variable {E : Type} [MetricSpace E]

end Chains

namespace RudinSeq

variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

end RudinSeq

namespace Plane

open Chains
open RudinSeq (Section)

section heights

variable (U : Section Q)

theorem Section.bounds : (1 : ℝ) ≤ U.i ∧ (U.i : ℝ) ≤ U.j ∧ (U.j : ℝ) + 2 ≤ (stage U.k).L :=
  ⟨by exact_mod_cast U.one_le_i, by exact_mod_cast U.i_le_j,
    by exact_mod_cast (U.j_lt : U.j + 1 < (stage U.k).L)⟩

theorem heights_subset_Ioo : heights U ⊆ Ioo 0 1 := fun _ hy => (Islice_subset_orect _ _ hy).2

theorem heights_subset_Icc : heights U ⊆ Icc 0 1 :=
  (heights_subset_Ioo U).trans Ioo_subset_Icc_self

theorem isCompact_heights : IsCompact (heights U) :=
  isCompact_Icc.of_isClosed_subset ((isClosed_Islice _ _).preimage (by fun_prop))
    (heights_subset_Icc U)

theorem box_subset_rect {s t : Set ℝ} (hs : s ⊆ Icc (U.i : ℝ) (U.j + 1)) (ht : t ⊆ Icc 0 1) :
    s ×ˢ t ⊆ rect (stage U.k).L := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  exact fun p hp => ⟨⟨by linarith [(hs hp.1).1], by linarith [(hs hp.1).2]⟩, ht hp.2⟩

end heights

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution (W : Section Q) {C : Set E} (hC : IsPreconnected C) (hCW : C ⊆ W.carrier)
    {x y : ℝ} (hy : y ∈ heights W) (hxC : (stage W.k).φ (x, y) ∈ C)
    (hx : x ∈ Icc (W.i : ℝ) (W.j + 1)) : C ⊆ arc W y := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds W
  set φ := (stage W.k).φ
  have hinj := (stage W.k).emb.inj
  set X := Icc (W.i : ℝ) (W.j + 1)
  have hsub : X ×ˢ heights W ⊆ rect (stage W.k).L := box_subset_rect W subset_rfl (heights_subset_Icc W)
  -- two points of `C` have the same height
  have key : ∀ x₁ y₁ x₂ y₂, x₁ ∈ X → y₁ ∈ heights W → x₂ ∈ X → y₂ ∈ heights W →
      φ (x₁, y₁) ∈ C → φ (x₂, y₂) ∈ C → ¬ y₁ < y₂ := by
    intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ h₁ h₂ hlt
    have hno : ¬ Icc y₁ y₂ ⊆ heights W := fun hs => by
      have hiX : (W.i : ℝ) ∈ X := ⟨le_rfl, by linarith⟩
      have := Islice_noInterval _ (Section.inRun W hiX hiX).good_left
        (y₁ := y₁) (y₂ := y₂) fun t ht => hs ht
      linarith
    obtain ⟨z, hz, hzH⟩ := not_subset.1 hno
    have hz₁ : y₁ < z := lt_of_le_of_ne hz.1 (fun h => hzH (h ▸ hy₁))
    have hz₂ : z < y₂ := lt_of_le_of_ne hz.2 (fun h => hzH (h.symm ▸ hy₂))
    set A := φ '' (X ×ˢ (heights W ∩ Iic z))
    set B := φ '' (X ×ˢ (heights W ∩ Ici z))
    have hcA : IsClosed A := ((isCompact_Icc.prod ((isCompact_heights W).inter_right
      isClosed_Iic)).image_of_continuousOn ((stage W.k).emb.cont.mono
        (fun p hp => hsub ⟨hp.1, hp.2.1⟩))).isClosed
    have hcB : IsClosed B := ((isCompact_Icc.prod ((isCompact_heights W).inter_right
      isClosed_Ici)).image_of_continuousOn ((stage W.k).emb.cont.mono
        (fun p hp => hsub ⟨hp.1, hp.2.1⟩))).isClosed
    have hCAB : C ⊆ A ∪ B := by
      intro q hq
      have := hCW hq
      rw [carrier_eq] at this
      obtain ⟨⟨x', y'⟩, ⟨hx', hy'⟩, rfl⟩ := this
      rcases le_total y' z with h | h
      · exact Or.inl ⟨(x', y'), ⟨Ioo_subset_Icc_self hx', hy', h⟩, rfl⟩
      · exact Or.inr ⟨(x', y'), ⟨Ioo_subset_Icc_self hx', hy', h⟩, rfl⟩
    have hdisj : C ∩ (A ∩ B) = ∅ := by
      ext q
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro - ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, he⟩
      have := hinj (hsub ⟨hp₂.1, hp₂.2.1⟩) (hsub ⟨hp₁.1, hp₁.2.1⟩) he
      subst this
      exact hzH (le_antisymm (mem_Iic.1 hp₁.2.2) (mem_Ici.1 hp₂.2.2) ▸ hp₁.2.1)
    have hmemA : ∀ x' y', x' ∈ X → y' ∈ heights W → φ (x', y') ∈ A → y' ≤ z := by
      rintro x' y' hx' hy' ⟨p, hp, he⟩
      have := hinj (hsub ⟨hp.1, hp.2.1⟩) (hsub ⟨hx', hy'⟩) he
      subst this
      exact hp.2.2
    have hmemB : ∀ x' y', x' ∈ X → y' ∈ heights W → φ (x', y') ∈ B → z ≤ y' := by
      rintro x' y' hx' hy' ⟨p, hp, he⟩
      have := hinj (hsub ⟨hp.1, hp.2.1⟩) (hsub ⟨hx', hy'⟩) he
      subst this
      exact hp.2.2
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hC A B hcA hcB hCAB hdisj with h | h
    · linarith [hmemA _ _ hx₂ hy₂ (h h₂)]
    · linarith [hmemB _ _ hx₁ hy₁ (h h₁)]
  intro q hq
  have := hCW hq
  rw [carrier_eq] at this
  obtain ⟨⟨x', y'⟩, ⟨hx', hy'⟩, rfl⟩ := this
  have h1 := key x y x' y' hx hy (Ioo_subset_Icc_self hx') hy' hxC hq
  have h2 := key x' y' x y (Ioo_subset_Icc_self hx') hy' hx hy hq hxC
  have : y' = y := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
  subst this
  exact ⟨(x', y'), ⟨hx', rfl⟩, rfl⟩
