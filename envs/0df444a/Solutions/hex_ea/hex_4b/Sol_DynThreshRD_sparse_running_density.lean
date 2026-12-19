-- Prove2me | solution 1 for DynThreshRD.sparse_running_density
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:53:07.31277+00:00
-- url     : https://prove2.me/submissions/475a3edf-a2fe-493a-898d-f78d14299249

import Definitions.hex_80.hex_b5.Def_DynThreshRD_SparseDesign

open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false

private lemma base_density (B : Set ℝ) (hB : MeasurableSet B) :
    base B = ∫⁻ z in B, ENNReal.ofReal (flat z) := by
  have he : (fun z => ENNReal.ofReal (flat z)) = (Ioc (-(1/2):ℝ) (1/2)).indicator (fun _ => (1:ℝ≥0∞)) := by
    funext z
    by_cases hz : z ∈ Ioc (-(1/2):ℝ) (1/2) <;> simp only [flat,Set.indicator,hz,if_true,if_false,Pi.one_apply,ENNReal.ofReal_one,ENNReal.ofReal_zero]
  rw [he,lintegral_indicator measurableSet_Ioc,lintegral_const,Measure.restrict_apply_univ,
    one_mul,Measure.restrict_apply measurableSet_Ioc,base,Measure.restrict_apply hB,inter_comm]

private lemma ordinary_density (t : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    ordinary t B = ∫⁻ z in B, ENNReal.ofReal (flat z * bump (z / width t)) := by
  have he : (fun z => ENNReal.ofReal (flat z * bump (z / width t))) =
      (Ioc (-(1/2):ℝ) (1/2)).indicator (weight t) := by
    funext z
    by_cases hz : z ∈ Ioc (-(1/2):ℝ) (1/2) <;> simp only [flat,Set.indicator,hz,if_true,if_false,Pi.one_apply,one_mul,zero_mul,weight,ENNReal.ofReal_zero]
  rw [ordinary,withDensity_apply _ hB,base,Measure.restrict_restrict hB,he,
    lintegral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,inter_comm]

private lemma bottom_image (B : Set ℝ) : (⊥ : EReal) ∉ (fun x : ℝ => (x : EReal)) '' B := by
  rintro ⟨_,_,h⟩; exact EReal.coe_ne_bot _ h
private lemma extend_real (ν : Measure ℝ) (B : Set ℝ) (hB : MeasurableSet B) :
    extendBottom ν ((fun x : ℝ => (x : EReal)) '' B) = ν B := by
  have hm := EReal.measurableEmbedding_coe.measurableSet_image' hB
  simp [extendBottom,Measure.map_apply measurable_coe_real_ereal hm,
    Set.preimage_image_eq _ EReal.coe_injective,Measure.dirac_apply' _ hm,bottom_image]

open Classical in
private lemma density_succ (t : ℕ) (s : PHist (t+1)) (z : ℝ) :
    density (t+1) s z = (if t+1 = slot ⌊first s⌋₊ then flat z * (if active (⌊first s⌋₊/2) ∧ ⌊first s⌋₊%2=1 then bump (z / width (⌊first s⌋₊/2)) else 1) else 0) := by
  classical
  rfl

theorem solution : IsRunningDensity model ⊤ density := by
  classical
  intro t _ s
  constructor
  · intro z
    cases t
    · exact le_rfl
    · rw [density_succ]
      split_ifs <;> first | exact le_rfl | apply mul_nonneg
      all_goals first | exact zero_le_one | exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
                      | exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · intro B hB
    have hm := EReal.measurableEmbedding_coe.measurableSet_image' hB
    cases t with
    | zero =>
      change Measure.dirac (⊥ : EReal) _ = ∫⁻ _ in B, ENNReal.ofReal 0
      simp [Measure.dirac_apply' _ hm,bottom_image]
    | succ t =>
      let j := ⌊first s⌋₊
      change run (t+1) j _ = _
      by_cases hs : t+1 = slot j
      · simp only [run,if_pos hs]
        unfold scheduled
        by_cases hBump : active (j/2) ∧ j%2=1
        · rw [if_pos hBump,extend_real _ B hB,ordinary_density _ B hB]
          simp only [density_succ,show t+1=slot ⌊first s⌋₊ from hs,show active (⌊first s⌋₊/2) ∧ ⌊first s⌋₊%2=1 from hBump,and_self,if_true]
          rfl
        · rw [if_neg hBump,extend_real _ B hB,base_density B hB]
          simp only [density_succ,show t+1=slot ⌊first s⌋₊ from hs,show ¬(active (⌊first s⌋₊/2) ∧ ⌊first s⌋₊%2=1) from hBump,if_true,if_false,mul_one]
      · simp [run,hs,density_succ,show t+1≠slot ⌊first s⌋₊ from hs,Measure.dirac_apply' _ hm,bottom_image]
