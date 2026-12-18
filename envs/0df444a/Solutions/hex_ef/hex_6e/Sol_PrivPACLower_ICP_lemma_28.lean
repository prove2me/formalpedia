-- Prove2me | solution 1 for PrivPACLower.ICP.lemma_28
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T21:29:01.93048+00:00
-- url     : https://prove2.me/submissions/a1733583-dc6c-492b-883d-3fe99adc4423

import Mathlib
import Definitions.hex_ab.hex_09.Def_PrivateUniformGen_Characterization_Privacy
import Definitions.hex_3c.hex_26.Def_PrivPACLower_ICP_Learning
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
set_option autoImplicit false
noncomputable section
open PrivPACLower.ICP PrivateUniformGen.Characterization
namespace ReplaceOne
variable {X Z : Type*} {q : ℕ}
lemma normWeight (μ : PMF Z) (q : ℕ) :
    ∑' S : Fin q → Z, sampleWeight μ S = 1 := by
  induction q with
  | zero => simp [sampleWeight]
  | succ q ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (q+1) => Z)).tsum_eq (sampleWeight μ), ENNReal.tsum_prod']
    have e (z : Z) (S : Fin q → Z) :
        sampleWeight μ (Fin.consEquiv (fun _ : Fin (q+1) => Z) (z,S)) =
          μ z * sampleWeight μ S := by
      change (∏ i, μ ((Fin.cons z S : Fin (q+1) → Z) i)) = _
      rw [Fin.prod_univ_succ]
      simp [sampleWeight]
    simp_rw [e,ENNReal.tsum_mul_left,ih,mul_one]
    exact μ.tsum_coe

def flipAt (i : Fin q) (p : (Fin q → Z) × Z) : (Fin q → Z) × Z :=
  (Function.update p.1 i p.2,p.1 i)

def flipEquiv (i : Fin q) : Equiv.Perm ((Fin q → Z) × Z) :=
  Function.Involutive.toPerm (flipAt i) (by
    intro p
    simp [flipAt])

lemma flipWeight (i : Fin q) (μ : PMF Z) (S : Fin q → Z) (z : Z) :
    sampleWeight μ (Function.update S i z) * μ (S i) = sampleWeight μ S * μ z := by
  unfold sampleWeight
  have a : ∏ j ∈ Finset.univ.erase i, μ (Function.update S i z j) =
      ∏ j ∈ Finset.univ.erase i, μ (S j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),a, Function.update_self,
    ← Finset.mul_prod_erase Finset.univ (fun j => μ (S j)) (Finset.mem_univ i)]
  ac_rfl

def bad (z : X × Bool) := {h : X → Bool | h z.1 ≠ z.2}
lemma mb (z : X × Bool) : MeasurableSet (bad z) :=
  (show Measurable (fun h : X → Bool => h z.1) from measurable_pi_apply _) (measurableSet_singleton z.2).compl

lemma pop (ν : Measure (X → Bool)) (μ : PMF (X × Bool)) :
    (∫⁻ h, populationError μ h ∂ν) = ∑' z, μ z * ν (bad z) := by
  let : Countable μ.support := μ.support_countable.to_subtype
  have restrict (f : X × Bool → ℝ≥0∞) :
      ∑' z, μ z * f z = ∑' z : μ.support, μ z.val * f z.val := by
    symm
    apply tsum_subtype_eq_of_support_subset (s:=μ.support) (f:=fun z => μ z * f z)
    intro z hz
    by_contra h
    exact hz (by simp [(μ.apply_eq_zero_iff z).mpr h])
  have a (h : X → Bool) : populationError μ h =
      ∑' z : μ.support, μ z.val * (bad z.val).indicator 1 h := by
    rw [← restrict (fun z => (bad z).indicator 1 h)]
    unfold populationError
    apply tsum_congr; intro z; by_cases e : h z.1 = z.2 <;> simp [e,Set.indicator,bad]
  simp_rw [a]
  rw [restrict (fun z => ν (bad z)),lintegral_tsum]
  · apply tsum_congr
    intro z
    rw [lintegral_const_mul _ (measurable_one.indicator (mb _)),lintegral_indicator_one (mb _)]
  · intro z
    exact (measurable_const.mul (measurable_one.indicator (mb _))).aemeasurable

lemma emp (ν : Measure (X → Bool)) (S : Fin q → X × Bool) :
    (∫⁻ h, empiricalError S h ∂ν) = (q : ℝ≥0∞)⁻¹ * ∑' i, ν (bad (S i)) := by
  have a (h : X → Bool) : empiricalError S h =
      (q : ℝ≥0∞)⁻¹ * ∑' i, (bad (S i)).indicator 1 h := by
    rw [empiricalError, ENNReal.div_eq_inv_mul, tsum_fintype]
    congr 1; apply Finset.sum_congr rfl; intro i _
    by_cases e : h (S i).1 = (S i).2 <;> simp [e,Set.indicator,bad]
  simp_rw [a]
  have hm (i : Fin q) : Measurable ((bad (S i)).indicator (1 : (X → Bool) → ℝ≥0∞)) :=
    measurable_one.indicator (mb _)
  rw [lintegral_const_mul _ (Measurable.tsum hm),
    lintegral_tsum (fun i => (hm i).aemeasurable)]
  simp_rw [lintegral_indicator_one (mb _)]

lemma perIndex (i : Fin q) (μ : PMF (X × Bool)) (M : Learner X q) (ε δ : ℝ)
    (he : 0 < ε) (hd : 0 ≤ δ) (hp : IsDP M ε δ) :
    expectedPopulation μ M ≤ ENNReal.ofReal (Real.exp ε) *
      (∑' S, sampleWeight μ S * (M S : Measure (X → Bool)) (bad (S i))) + ENNReal.ofReal δ := by
  let err := fun S z => (M S : Measure (X → Bool)) (bad z)
  let g := fun p : (Fin q → X × Bool) × (X × Bool) => sampleWeight μ p.1 * μ p.2 * err p.1 p.2
  have a : expectedPopulation μ M = ∑' p, g (flipEquiv i p) := by
    rw [Equiv.tsum_eq,ENNReal.tsum_prod']
    unfold expectedPopulation
    apply tsum_congr
    intro S
    rw [pop,← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro z
    exact (mul_assoc _ _ _).symm
  have b (S : Fin q → X × Bool) (z : X × Bool) :
      err (Function.update S i z) (S i) ≤ ENNReal.ofReal (Real.exp ε) * err S (S i) + ENNReal.ofReal δ := by
    have h : (err (Function.update S i z) (S i)).toReal ≤ Real.exp ε * (err S (S i)).toReal + δ := by
      by_cases e : z = S i
      · subst z
        rw [Function.update_eq_self]
        exact le_add_of_le_of_nonneg (le_mul_of_one_le_left ENNReal.toReal_nonneg (Real.one_le_exp he.le)) hd
      apply hp _ _ _ _ (mb _)
      exact ⟨i, by simpa, fun j hj => Function.update_of_ne hj _ _⟩
    have hh := ENNReal.ofReal_le_ofReal h
    unfold err at *
    rwa [ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_add (by positivity) hd,
      ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  rw [a,ENNReal.tsum_prod']
  calc
    _ ≤ ∑' S, ∑' z, μ z * (ENNReal.ofReal (Real.exp ε) * (sampleWeight μ S * err S (S i)) +
         sampleWeight μ S * ENNReal.ofReal δ) := by
      apply ENNReal.tsum_le_tsum
      intro S
      apply ENNReal.tsum_le_tsum
      intro z
      change sampleWeight μ (Function.update S i z) * μ (S i) * err (Function.update S i z) (S i) ≤ _
      rw [flipWeight]
      exact (mul_le_mul_right (b S z) _).trans_eq (by ring)
    _ = _ := by
      simp_rw [ENNReal.tsum_mul_right,μ.tsum_coe,one_mul,ENNReal.tsum_add,
        ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,normWeight,one_mul]
      rfl

end ReplaceOne
open ReplaceOne

theorem solution {X : Type*} {q : ℕ} (hq : 1 ≤ q) (ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 ≤ δ ∧ δ < 1)
    (M : Learner X q) (hM : IsDP M ε δ) (μ : PMF (X × Bool)) :
    expectedPopulation μ M ≤ ENNReal.ofReal (Real.exp ε) * expectedSampleError μ M +
      ENNReal.ofReal δ := by
  let err := fun (S : Fin q → X × Bool) (i : Fin q) => (M S : Measure (X → Bool)) (bad (S i))
  have h : (∑' i, ∑' S, sampleWeight μ S * err S i) = (q : ℝ≥0∞) * expectedSampleError μ M := by
    rw [ENNReal.tsum_comm,expectedSampleError,← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro S
    rw [emp,ENNReal.tsum_mul_left,mul_left_comm (q : ℝ≥0∞),← mul_assoc (q : ℝ≥0∞),
      ENNReal.mul_inv_cancel (by positivity) (by simp),one_mul]
  have a := ENNReal.tsum_le_tsum (fun i : Fin q => perIndex i μ M ε δ hε hδ.1 hM)
  change (∑' _ : Fin q, expectedPopulation μ M) ≤ ∑' i, (ENNReal.ofReal (Real.exp ε) *
      (∑' S, sampleWeight μ S * err S i) + ENNReal.ofReal δ) at a
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,h] at a
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  rw [mul_left_comm (ENNReal.ofReal _),← mul_add] at a
  exact (ENNReal.mul_le_mul_iff_right (by positivity : (q:ℝ≥0∞) ≠ 0) (by simp)).mp a

end
