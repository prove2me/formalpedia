-- Prove2me | solution 1 for ProbabilityTheory.integral_iSup_norm_rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:45:03.038862+00:00
-- url     : https://prove2.me/submissions/fea41dfb-7398-4f99-93d5-c76c76f90639

import Theorems.hex_c0.hex_77.Thm_ProbabilityTheory_integral_iSup_le_norm_rpow_le
import Theorems.hex_6c.hex_1c.Thm_ProbabilityTheory_measurable_iSup_of_rightContinuous
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Filter Finset Function TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal Topology

theorem solution {ι Ω E : Type*} [LinearOrder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E}
    {𝓕 : Filtration ι mΩ} [IsFiniteMeasure P]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    (hmar : Martingale X 𝓕 P)
    (hX_cont : ∀ ω, IsRightContinuous (X · ω)) {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ p ∂P ≤
      (.ofReal ((p / (p - 1)) ^ p : ℝ)) * ⨆ t, ∫⁻ ω, ‖X t ω‖ₑ ^ p ∂P := by
  classical
  have hp0 : 0 < p := by linarith
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense ι
  let S := D ∪ {x : ι | 𝓝[>] x = ⊥}
  have hSc : S.Countable := hDc.union countable_setOfPred_isolated_right
  let : Countable S := hSc.to_subtype
  have hS (ω : Ω) : (⨆ s : S, ‖X s ω‖ₑ) = ⨆ i, ‖X i ω‖ₑ := by
    refine iSup_eq_of_forall_le_of_forall_lt_exists_gt (fun s => ?_) (fun a ha => ?_)
    · exact le_iSup (fun i => ‖X i ω‖ₑ) s
    · obtain ⟨i, hi⟩ := lt_iSup_iff.1 ha
      by_cases hni : 𝓝[>] i = ⊥
      · exact ⟨⟨i, Set.mem_union_right _ hni⟩, hi⟩
      · simp only [nhdsGT_eq_bot_iff, IsTop, not_or, not_forall, not_le, not_exists] at hni
        obtain ⟨j, hj⟩ := hni.1
        have hc : IsRightContinuous (fun x => ‖X x ω‖ₑ) :=
          (hX_cont ω).continuous_comp continuous_enorm
        have H := (hc i).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hi)
        simp only [mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hj, Set.mem_Ioc] at H
        obtain ⟨u, hu⟩ := H
        have hu2 := hni.2 u
        simp only [CovBy, not_lt, not_and, not_forall, not_le] at hu2
        obtain ⟨v, hiv, hvu⟩ := hu2 hu.1.1
        obtain ⟨k, hk⟩ := hDd.exists_mem_open isOpen_Ioo ⟨v, hiv, hvu⟩
        exact ⟨⟨k, Set.mem_union_left _ hk.1⟩, hu.2 hk.2⟩
  let F (s : S) (ω : Ω) := (⨆ t ≤ (s : ι), ‖X t ω‖ₑ) ^ p
  have hF : ∀ s, Measurable (F s) := by
    intro s
    have hm (i : ι) : Measurable (fun ω => ‖X i ω‖ₑ) :=
      ((hmar.stronglyMeasurable i).enorm).mono (𝓕.le _) le_rfl
    have H : Measurable (fun ω => ⨆ i : Set.Iic (s : ι), ‖X i ω‖ₑ) := by
      have he : (fun ω => ⨆ i : Set.Iic (s : ι), ‖X i ω‖ₑ) =
          ⨆ i : Set.Iic (s : ι), (fun ω => ‖X i ω‖ₑ) := by
        ext ω
        simp [iSup_apply]
      rw [he]
      apply measurable_iSup_of_rightContinuous
      · intro ω a
        refine ((hX_cont ω).continuous_comp continuous_enorm a).comp ?_ ?_
        · exact continuous_subtype_val.continuousWithinAt
        · exact fun x => by simp
      · exact fun i => hm i
    have H' : Measurable (fun ω => (⨆ i : Set.Iic (s : ι), ‖X i ω‖ₑ) ^ p) :=
      (ENNReal.continuous_rpow_const (y := p)).measurable.comp H
    have he' : F s = (fun ω => (⨆ i : Set.Iic (s : ι), ‖X i ω‖ₑ) ^ p) := by
      funext ω
      change (⨆ t ≤ (s : ι), ‖X t ω‖ₑ) ^ p = (⨆ i : Set.Iic (s : ι), ‖X i ω‖ₑ) ^ p
      congr 1
      exact le_antisymm (iSup₂_le fun t ht => le_iSup (fun i : Set.Iic (s : ι) => ‖X i.1 ω‖ₑ) ⟨t, ht⟩)
        (iSup_le fun i : Set.Iic (s : ι) => le_iSup₂ (f := fun t _ => ‖X t ω‖ₑ) i.1 i.2)
    rw [he']
    exact H'
  have hdir : Directed (· ≤ ·) F := by
    intro a b
    refine ⟨max a b, ?_, ?_⟩
    all_goals
      intro ω
      apply ENNReal.rpow_le_rpow _ hp0.le
      refine iSup₂_le fun t ht => le_iSup₂_of_le t ?_ le_rfl
      exact ht.trans (by exact_mod_cast (show _ ≤ max a b from by simp))
  have heq (ω : Ω) : (⨆ t, ‖X t ω‖ₑ) ^ p = ⨆ s, F s ω := by
    rw [← hS ω]
    apply le_antisymm
    · rw [← ENNReal.rpow_inv_rpow hp0.ne' (⨆ s, F s ω)]
      apply ENNReal.rpow_le_rpow _ hp0.le
      refine iSup_le fun s => ?_
      rw [← ENNReal.rpow_le_rpow_iff hp0, ENNReal.rpow_inv_rpow hp0.ne']
      exact (ENNReal.rpow_le_rpow (le_iSup₂ (f := fun (t : ι) (_ : t ≤ (s : ι)) => ‖X t ω‖ₑ) (s : ι) le_rfl) hp0.le).trans
        (le_iSup (fun s => F s ω) s)
    · refine iSup_le fun s => ENNReal.rpow_le_rpow ?_ hp0.le
      rw [hS ω]
      exact iSup₂_le fun t ht => le_iSup (fun i : ι => ‖X i ω‖ₑ) t
  simp_rw [heq]
  rw [lintegral_iSup_directed_of_measurable hF hdir]
  refine iSup_le fun s => ?_
  exact (integral_iSup_le_norm_rpow_le hmar s hX_cont hp).trans
    (mul_le_mul_of_nonneg_left (le_iSup (fun t : ι => ∫⁻ ω, ‖X t ω‖ₑ ^ p ∂P) (s : ι)) bot_le)
