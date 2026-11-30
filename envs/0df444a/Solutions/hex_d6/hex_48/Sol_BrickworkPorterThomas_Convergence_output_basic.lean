-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.output_basic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:04:40.283929+00:00
-- url     : https://prove2.me/submissions/730ce3f7-9c75-471d-a5c6-ce2dedee2770

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
open MeasureTheory BrickworkPorterThomas.Convergence
open scoped ComplexConjugate
namespace BPT_F4
instance secondCountable_Mat (ι : Type) [Fintype ι] : SecondCountableTopology (Matrix ι ι ℂ) :=
  inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
instance secondCountable_SU (ι : Type) [Fintype ι] [DecidableEq ι] : SecondCountableTopology (SU ι) :=
  TopologicalSpace.Subtype.secondCountableTopology _
theorem liftGate_mul {N : ℕ} (e : Fin 2 ↪ Fin N) (A B : QMat 2) :
    liftGate e A * liftGate e B = liftGate e (A * B) := by
  classical
  ext x y
  simp only [Matrix.mul_apply, liftGate]
  by_cases hxy : ∀ q, q ∉ Set.range e → x q = y q
  · rw [if_pos hxy]
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun z : Bits N => z ∘ e)]
    refine Finset.sum_congr rfl fun w _ => ?_
    let zw : Bits N := fun q => if q = e 0 then w 0 else if q = e 1 then w 1 else x q
    have hzw : zw ∘ e = w := by
      funext i; fin_cases i
      · simp [zw]
      · simp [zw, e.injective.ne (show (1 : Fin 2) ≠ 0 by decide)]
    have hagree : ∀ q, q ∉ Set.range e → x q = zw q := by
      intro q hq
      have h0 : q ≠ e 0 := fun h => hq ⟨0, h.symm⟩
      have h1 : q ≠ e 1 := fun h => hq ⟨1, h.symm⟩
      simp [zw, h0, h1]
    rw [Finset.sum_eq_single_of_mem zw (by simp [hzw])]
    · rw [if_pos hagree, if_pos (fun q hq => (hagree q hq).symm.trans (hxy q hq)), hzw]
    · intro z hz hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      by_cases hz1 : ∀ q, q ∉ Set.range e → x q = z q
      · exfalso; apply hne
        funext q
        by_cases hq : q ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hq
          have := congrFun hz i; have h2 := congrFun hzw i
          simp only [Function.comp_apply] at this h2
          rw [this, h2]
        · rw [← hz1 q hq, hagree q hq]
      · rw [if_neg hz1, zero_mul]
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz1 : ∀ q, q ∉ Set.range e → x q = z q
    · by_cases hz2 : ∀ q, q ∉ Set.range e → z q = y q
      · exact absurd (fun q hq => (hz1 q hq).trans (hz2 q hq)) hxy
      · rw [if_neg hz2, mul_zero]
    · rw [if_neg hz1, zero_mul]
theorem liftGate_one {N : ℕ} (e : Fin 2 ↪ Fin N) : liftGate e (1 : QMat 2) = 1 := by
  classical
  ext x y
  simp only [liftGate, Matrix.one_apply]
  by_cases hxy : ∀ q, q ∉ Set.range e → x q = y q
  · rw [if_pos hxy]
    by_cases h : x = y
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h2; apply h; funext q
      by_cases hq : q ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hq; exact congrFun h2 i
      · exact hxy q hq
  · rw [if_neg hxy, if_neg]
    rintro rfl; exact hxy (fun _ _ => rfl)
theorem liftGate_star {N : ℕ} (e : Fin 2 ↪ Fin N) (A : QMat 2) :
    star (liftGate e A) = liftGate e (star A) := by
  classical
  ext x y
  simp only [Matrix.star_apply, liftGate]
  by_cases hxy : ∀ q, q ∉ Set.range e → x q = y q
  · rw [if_pos hxy, if_pos (fun q hq => (hxy q hq).symm)]
  · rw [if_neg hxy, if_neg (fun h => hxy (fun q hq => (h q hq).symm)), star_zero]
theorem liftGate_mem {N : ℕ} (e : Fin 2 ↪ Fin N) (G : SU4) :
    liftGate e G.val ∈ Matrix.unitaryGroup (Bits N) ℂ := by
  have hG := (Matrix.mem_specialUnitaryGroup_iff.mp G.2).1
  rw [Matrix.mem_unitaryGroup_iff] at hG ⊢
  rw [liftGate_star, liftGate_mul, hG, liftGate_one]
theorem layerMat_mem (M j : ℕ) (g : Fin M → SU4) :
    layerMat M j g ∈ Matrix.unitaryGroup (Bits (2 * M)) ℂ := by
  unfold layerMat
  apply Submonoid.list_prod_mem
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨p, _, rfl⟩ := hx
  exact liftGate_mem _ _
theorem circuitMat_mem (M l : ℕ) (g : Gates M l) :
    circuitMat M l g ∈ Matrix.unitaryGroup (Bits (2 * M)) ℂ := by
  unfold circuitMat
  suffices ∀ (L : List (Fin l)) (U : QMat (2 * M)), U ∈ Matrix.unitaryGroup (Bits (2 * M)) ℂ →
      L.foldl (fun U (j : Fin l) => layerMat M j.val (g j) * U) U ∈
        Matrix.unitaryGroup (Bits (2 * M)) ℂ from this _ _ (Submonoid.one_mem _)
  intro L
  induction L with
  | nil => intro U hU; exact hU
  | cons a L ih => intro U hU; exact ih _ (Submonoid.mul_mem _ (layerMat_mem _ _ _) hU)
theorem continuous_liftGate {N : ℕ} (e : Fin 2 ↪ Fin N) :
    Continuous (fun G : QMat 2 => liftGate e G) := by
  classical
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [liftGate]
  split_ifs
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const
theorem continuous_layerMat (M j : ℕ) : Continuous (fun g : Fin M → SU4 => layerMat M j g) := by
  unfold layerMat
  apply continuous_list_prod
  intro p _
  exact (continuous_liftGate _).comp (continuous_subtype_val.comp (continuous_apply p))
theorem continuous_circuitMat (M l : ℕ) : Continuous (circuitMat M l) := by
  unfold circuitMat
  suffices ∀ (L : List (Fin l)) (U : Gates M l → QMat (2 * M)), Continuous U →
      Continuous (fun g => L.foldl (fun U (j : Fin l) => layerMat M j.val (g j) * U) (U g)) from
    this _ _ continuous_const
  intro L
  induction L with
  | nil => intro U hU; exact hU
  | cons a L ih =>
    intro U hU
    exact ih (fun g => layerMat M a.val (g a) * U g)
      (((continuous_layerMat M a.val).comp (continuous_apply a)).mul hU)
instance haarSU_prob (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsProbabilityMeasure (haarSU ι) := ⟨Measure.haarMeasure_self⟩
instance gateLaw_prob (M l : ℕ) : IsProbabilityMeasure (gateLaw M l) := by
  unfold gateLaw; infer_instance
theorem measurable_circuitMat (M l : ℕ) : Measurable (circuitMat M l) :=
  (continuous_circuitMat M l).measurable
theorem col_norm {N : ℕ} {U : QMat N} (hU : U ∈ Matrix.unitaryGroup (Bits N) ℂ) (z : Bits N) :
    ∑ y, ‖U y z‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) z) z
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h2 : ∑ y, (star (U y z) * U y z) = ((∑ y, ‖U y z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [RCLike.star_def, Complex.conj_mul']
  rw [h2] at h
  exact_mod_cast h
theorem entry_sq_le {N : ℕ} {U : QMat N} (hU : U ∈ Matrix.unitaryGroup (Bits N) ℂ) (b z : Bits N) :
    ‖U b z‖ ^ 2 ≤ 1 := by
  rw [← col_norm hU z]
  exact Finset.single_le_sum (f := fun y => ‖U y z‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)
theorem haar_mem {N : ℕ} (U : SU (Bits N)) : U.val ∈ Matrix.unitaryGroup (Bits N) ℂ :=
  (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
theorem continuous_outProb {N : ℕ} (b : Bits N) : Continuous (fun U : QMat N => outProb b U) := by
  unfold outProb
  exact ((continuous_apply _).comp (continuous_apply _)).norm.pow 2
theorem output_basic_aux (M l : ℕ) (b : Bits (2 * M)) :
    IsProbabilityMeasure (outputLaw M l b) ∧ outputLaw M l b (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
    IsProbabilityMeasure (haarOutputLaw (2 * M) b) ∧
    haarOutputLaw (2 * M) b (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
    (∀ j : ℕ, ∫ x, x ^ j ∂outputLaw M l b =
      ∫ U, (‖U b (zeroBits (2 * M))‖ ^ 2) ^ j ∂circuitLaw M l) ∧
    (∀ j : ℕ, ∫ x, x ^ j ∂haarOutputLaw (2 * M) b =
      ∫ U, (‖U b (zeroBits (2 * M))‖ ^ 2) ^ j ∂haarLaw (2 * M)) := by
  have hc1 : Continuous fun g => outProb b (circuitMat M l g) :=
    (continuous_outProb b).comp (continuous_circuitMat M l)
  have hc2 : Continuous fun U : SU (Bits (2 * M)) => outProb b U.val :=
    (continuous_outProb b).comp continuous_subtype_val
  have hIcc : MeasurableSet (Set.Icc (0 : ℝ) 1)ᶜ := measurableSet_Icc.compl
  refine ⟨Measure.isProbabilityMeasure_map hc1.measurable.aemeasurable, ?_,
    Measure.isProbabilityMeasure_map hc2.measurable.aemeasurable, ?_, ?_, ?_⟩
  · unfold outputLaw
    rw [Measure.map_apply hc1.measurable hIcc]
    convert measure_empty (μ := gateLaw M l)
    ext g
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_not]
    exact ⟨by unfold outProb; positivity, entry_sq_le (circuitMat_mem M l g) _ _⟩
  · unfold haarOutputLaw
    rw [Measure.map_apply hc2.measurable hIcc]
    convert measure_empty (μ := haarSU (Bits (2 * M)))
    ext U
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_not]
    exact ⟨by unfold outProb; positivity, entry_sq_le (haar_mem U) _ _⟩
  · intro j
    unfold outputLaw circuitLaw
    show _ = ∫ U, outProb b U ^ j ∂ _
    rw [integral_map hc1.measurable.aemeasurable (by fun_prop),
      integral_map (measurable_circuitMat M l).aemeasurable
        (f := fun U => outProb b U ^ j) ((continuous_outProb b).pow j).aestronglyMeasurable]
  · intro j
    unfold haarOutputLaw haarLaw
    show _ = ∫ U, outProb b U ^ j ∂ _
    rw [integral_map hc2.measurable.aemeasurable (by fun_prop),
      integral_map continuous_subtype_val.measurable.aemeasurable
        (f := fun U => outProb b U ^ j) ((continuous_outProb b).pow j).aestronglyMeasurable]
end BPT_F4
open BrickworkPorterThomas.Convergence in
theorem solution (M l : ℕ) (b : Bits (2 * M)) :
    IsProbabilityMeasure (outputLaw M l b) ∧ outputLaw M l b (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
    IsProbabilityMeasure (haarOutputLaw (2 * M) b) ∧
    haarOutputLaw (2 * M) b (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
    (∀ j : ℕ, ∫ x, x ^ j ∂outputLaw M l b =
      ∫ U, (‖U b (zeroBits (2 * M))‖ ^ 2) ^ j ∂circuitLaw M l) ∧
    (∀ j : ℕ, ∫ x, x ^ j ∂haarOutputLaw (2 * M) b =
      ∫ U, (‖U b (zeroBits (2 * M))‖ ^ 2) ^ j ∂haarLaw (2 * M)) :=
  BPT_F4.output_basic_aux M l b
