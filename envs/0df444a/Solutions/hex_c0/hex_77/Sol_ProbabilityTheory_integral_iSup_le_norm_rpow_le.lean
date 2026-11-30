-- Prove2me | solution 1 for ProbabilityTheory.integral_iSup_le_norm_rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:47:38.475501+00:00
-- url     : https://prove2.me/submissions/6a4167ae-0e72-46f5-8840-a6002d0d8996

import Theorems.hex_80.hex_fc.Thm_AvramDividend_Classical_avram_ga_a432_discrete_Banach_martingale_Doob_Lp_maximal
import Theorems.hex_7a.hex_96.Thm_MeasureTheory_Martingale_indexComap
import Theorems.hex_6c.hex_1c.Thm_ProbabilityTheory_measurable_iSup_of_rightContinuous
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open MeasureTheory Filter Finset Function TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option maxHeartbeats 2000000 in
theorem solution {ι Ω E : Type*} [LinearOrder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E}
    {𝓕 : Filtration ι mΩ} [IsFiniteMeasure P]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    (hmar : Martingale X 𝓕 P) (T : ι)
    (hX_cont : ∀ ω, IsRightContinuous (X · ω)) {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, (⨆ t ≤ T, ‖X t ω‖ₑ) ^ p ∂P ≤
      (.ofReal ((p / (p - 1)) ^ p : ℝ)) * ∫⁻ ω, ‖X T ω‖ₑ ^ p ∂P := by
  classical
  have hp0 : 0 < p := by linarith
  let I := Set.Iic T
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense I
  let S := D ∪ {x : I | 𝓝[>] x = ⊥}
  have hSc : S.Countable := hDc.union countable_setOfPred_isolated_right
  let : Countable S := hSc.to_subtype
  have hS (ω : Ω) : (⨆ s : S, ‖X s.1.1 ω‖ₑ) = ⨆ i : I, ‖X i.1 ω‖ₑ := by
    refine iSup_eq_of_forall_le_of_forall_lt_exists_gt (fun s => ?_) (fun a ha => ?_)
    · exact le_iSup (fun i : I => ‖X i.1 ω‖ₑ) s.1
    · obtain ⟨i, hi⟩ := lt_iSup_iff.1 ha
      by_cases hni : 𝓝[>] i = ⊥
      · exact ⟨⟨i, Set.mem_union_right _ hni⟩, hi⟩
      · simp only [nhdsGT_eq_bot_iff, IsTop, not_or, not_forall, not_le, not_exists] at hni
        obtain ⟨j, hj⟩ := hni.1
        have hc : IsRightContinuous (fun x : I => ‖X x.1 ω‖ₑ) := by
          intro a
          refine ((hX_cont ω).continuous_comp continuous_enorm a.1).comp ?_ ?_
          · exact continuous_subtype_val.continuousWithinAt
          · exact fun x => by simp
        have H := (hc i).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hi)
        simp only [mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hj, Set.mem_Ioc] at H
        obtain ⟨u, hu⟩ := H
        have hu2 := hni.2 u
        simp only [CovBy, not_lt, not_and, not_forall, not_le] at hu2
        obtain ⟨v, hiv, hvu⟩ := hu2 hu.1.1
        obtain ⟨k, hk⟩ := hDd.exists_mem_open isOpen_Ioo ⟨v, hiv, hvu⟩
        exact ⟨⟨k, Set.mem_union_left _ hk.1⟩, hu.2 hk.2⟩
  let F (A : Finset S) (ω : Ω) := ⨆ s ∈ A, ‖X s.1.1 ω‖ₑ ^ p
  have hm (i : ι) : Measurable (fun ω => ‖X i ω‖ₑ ^ p) :=
    (ENNReal.continuous_rpow_const (y := p)).measurable.comp
      ((hmar.stronglyMeasurable i).enorm.mono (𝓕.le _) le_rfl)
  have hF (A : Finset S) : Measurable (F A) := by
    apply Measurable.iSup
    intro s
    apply Measurable.iSup
    intro _
    exact hm s.1.1
  have hdir : Directed (· ≤ ·) F := by
    intro A B
    refine ⟨A ∪ B, ?_, ?_⟩
    · intro ω
      exact iSup₂_le fun s hs => le_iSup₂ (f := fun s _ => ‖X s.1.1 ω‖ₑ ^ p)
        s (Finset.mem_union_left _ hs)
    · intro ω
      exact iSup₂_le fun s hs => le_iSup₂ (f := fun s _ => ‖X s.1.1 ω‖ₑ ^ p)
        s (Finset.mem_union_right _ hs)
  have heq (ω : Ω) : (⨆ t ≤ T, ‖X t ω‖ₑ) ^ p = ⨆ A, F A ω := by
    have he : (⨆ t ≤ T, ‖X t ω‖ₑ) = ⨆ i : I, ‖X i.1 ω‖ₑ :=
      le_antisymm (iSup₂_le fun t ht => le_iSup (fun i : I => ‖X i.1 ω‖ₑ) ⟨t, ht⟩)
        (iSup_le fun i : I => le_iSup₂ (f := fun t _ => ‖X t ω‖ₑ) i.1 i.2)
    rw [he, ← hS ω]
    apply le_antisymm
    · rw [← ENNReal.rpow_inv_rpow hp0.ne' (⨆ A, F A ω)]
      apply ENNReal.rpow_le_rpow _ hp0.le
      refine iSup_le fun s => ?_
      rw [← ENNReal.rpow_le_rpow_iff hp0, ENNReal.rpow_inv_rpow hp0.ne']
      exact (le_iSup₂ (f := fun s _ => ‖X s.1.1 ω‖ₑ ^ p) s
        (Finset.mem_singleton_self s)).trans (le_iSup (fun A => F A ω) {s})
    · refine iSup_le fun A => iSup₂_le fun s hs => ENNReal.rpow_le_rpow ?_ hp0.le
      exact le_iSup (fun s : S => ‖X s.1.1 ω‖ₑ) s
  simp_rw [heq]
  rw [lintegral_iSup_directed_of_measurable hF hdir]
  refine iSup_le fun A => ?_
  let B : Finset ι := insert T (A.image fun s => s.1.1)
  have hBT : T ∈ B := Finset.mem_insert_self _ _
  have hB (b : ι) (hb : b ∈ B) : b ≤ T := by
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact le_rfl
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
      exact s.1.2
  have hpos : 0 < B.card := Finset.card_pos.mpr ⟨T, hBT⟩
  let n := B.card - 1
  have hn : B.card = n + 1 := by omega
  let e := B.orderEmbOfFin hn
  let f (k : ℕ) : ι := e ⟨min k n, by omega⟩
  have hf : Monotone f := by
    intro a b hab
    apply e.monotone
    exact min_le_min_right n hab
  have hlast : f n = T := by
    have hmax : B.max' ⟨T, hBT⟩ = T :=
      le_antisymm (hB _ (Finset.max'_mem _ _)) (Finset.le_max' _ _ hBT)
    have H := Finset.orderEmbOfFin_last (s := B) hn (by omega)
    simpa [f, e, hmax] using H
  have hcover (s : S) (hs : s ∈ A) : ∃ k ∈ Finset.range (n+1), f k = s.1.1 := by
    have hb : s.1.1 ∈ B := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
    have hr : s.1.1 ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hb
    obtain ⟨k, hk⟩ := hr
    refine ⟨k.1, Finset.mem_range.mpr k.2, ?_⟩
    have hk' : k.1 ≤ n := by omega
    simpa [f, min_eq_left hk'] using hk
  let M (ω : Ω) := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    (fun k => ‖X (f k) ω‖)
  have hM (ω : Ω) : 0 ≤ M ω := by
    exact (norm_nonneg (X (f 0) ω)).trans (Finset.le_sup' (fun k => ‖X (f k) ω‖) (Finset.mem_range.mpr (by omega : 0 < n+1)))
  have hbound (ω : Ω) : F A ω ≤ ‖M ω‖ₑ ^ p := by
    refine iSup₂_le fun s hs => ENNReal.rpow_le_rpow ?_ hp0.le
    obtain ⟨k, hk, he⟩ := hcover s hs
    rw [← he]
    have hle : ‖X (f k) ω‖ ≤ M ω := Finset.le_sup' (fun k => ‖X (f k) ω‖) hk
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm, Real.nnnorm_of_nonneg (hM ω)]
    exact_mod_cast hle
  have H := AvramDividend.Classical.avram_ga_a432_discrete_Banach_martingale_Doob_Lp_maximal
    (hmar.indexComap hf) hp n
  change eLpNorm M (ENNReal.ofReal p) P ≤
    ENNReal.ofReal (p / (p - 1)) * eLpNorm (X (f n)) (ENNReal.ofReal p) P at H
  rw [hlast] at H
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le] at H
  have H' := ENNReal.rpow_le_rpow H hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at H'
  simp only [one_div, ENNReal.rpow_inv_rpow hp0.ne',
    ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ p / (p - 1)) hp0.le] at H'
  exact (lintegral_mono hbound).trans H'
