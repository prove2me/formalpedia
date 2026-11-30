-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.independentExponentialMarkProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:00:06.732454+00:00
-- url     : https://prove2.me/submissions/2a30aaaa-504e-452e-b675-58572a82040f

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (lambda : Real) (hl : 0 < lambda) :
    ∃ Q : Measure (Omega × (Nat → NNReal)), IsProbabilityMeasure Q ∧
      Measure.map Prod.fst Q = P ∧
      (∀ i : Nat, ∀ t : NNReal, Q {z | t < z.2 i} =
        ENNReal.ofReal (Real.exp (-lambda * (t : Real)))) ∧
      (∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) →
        Q {z | ∀ i : Fin k, z.2 i ∈ A i} =
          ∏ i : Fin k, Q {z | z.2 i ∈ A i}) ∧
      (∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        Q {z | z.1 ∈ B ∧ ∀ i : Fin k, z.2 i ∈ A i} =
          P B * Q {z | ∀ i : Fin k, z.2 i ∈ A i}) := by
  classical
  letI : IsProbabilityMeasure (expMeasure lambda) := isProbabilityMeasure_expMeasure hl
  let E := (expMeasure lambda).map Real.toNNReal
  letI : IsProbabilityMeasure E :=
    Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable
  have htail (t : NNReal) :
      E (Ioi t) = ENNReal.ofReal (Real.exp (-lambda * (t : Real))) := by
    have he : Real.toNNReal ⁻¹' Ioi t = Ioi (t : Real) := by
      ext x
      change t < x.toNNReal ↔ (t : Real) < x
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']
      exact lt_max_iff.trans (or_iff_left_of_imp fun h =>
        (not_lt_of_ge t.coe_nonneg h).elim)
    dsimp [E]
    rw [Measure.map_apply measurable_real_toNNReal measurableSet_Ioi,he,← compl_Iic,
      measure_compl measurableSet_Iic (measure_ne_top _ _),measure_univ,
      ← ofReal_cdf,cdf_expMeasure_eq hl,if_pos t.coe_nonneg]
    have hn : 0 ≤ 1 - Real.exp (-(lambda * (t : Real))) := sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hl.le t.coe_nonneg)))
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 hn]
    congr 1
    ring
  let V : Measure (Nat → NNReal) := Measure.infinitePi (fun _ : Nat => E)
  let Q := P.prod V
  have hcoord (i : Nat) (A : Set NNReal) (hA : MeasurableSet A) :
      Q {z | z.2 i ∈ A} = E A := by
    have he : {z : Omega × (Nat → NNReal) | z.2 i ∈ A} =
        (univ : Set Omega) ×ˢ ((fun x : Nat → NNReal => x i) ⁻¹' A) := by
      ext z
      simp
    rw [he,Measure.prod_prod,measure_univ,one_mul,← Measure.map_apply (measurable_pi_apply i) hA]
    exact congrArg (fun m : Measure NNReal => m A)
      (measurePreserving_eval_infinitePi (fun _ : Nat => E) i).map_eq
  refine ⟨Q,inferInstance,?_,?_,?_,?_⟩
  · exact (measurePreserving_fst (μ := P) (ν := V)).map_eq
  · intro i t
    rw [show {z : Omega × (Nat → NNReal) | t < z.2 i} =
      {z | z.2 i ∈ Ioi t} from rfl,hcoord i (Ioi t) measurableSet_Ioi,htail]
  · intro k A hA
    let B : Nat → Set NNReal := fun n => if h : n < k then A ⟨n,h⟩ else univ
    have he : {z : Omega × (Nat → NNReal) | ∀ i : Fin k, z.2 i ∈ A i} =
        (univ : Set Omega) ×ˢ Set.pi (Finset.range k : Set Nat) B := by
      ext z
      simp only [mem_ofPred_eq,mem_prod,mem_univ,true_and,Set.mem_pi,
        Finset.mem_coe,Finset.mem_range]
      constructor
      · intro hz n hn
        simpa [B,hn] using hz ⟨n,hn⟩
      · intro hz i
        simpa [B,i.isLt] using hz i i.isLt
    rw [he,Measure.prod_prod,measure_univ,one_mul]
    change Measure.infinitePi (fun _ : Nat => E) (Set.pi (Finset.range k : Set Nat) B) = _
    rw [Measure.infinitePi_pi _ (fun n hn => by
      have h := Finset.mem_range.mp hn
      simpa [B,h] using hA ⟨n,h⟩)]
    rw [← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i hi
    rw [hcoord i (A i) (hA i)]
    simp [B,i.isLt]
  · intro k A B hA hB
    let D : Set (Nat → NNReal) := {x | ∀ i : Fin k, x i ∈ A i}
    have he : {z : Omega × (Nat → NNReal) | z.1 ∈ B ∧ ∀ i : Fin k, z.2 i ∈ A i} =
        B ×ˢ D := rfl
    have hf : {z : Omega × (Nat → NNReal) | ∀ i : Fin k, z.2 i ∈ A i} =
        (univ : Set Omega) ×ˢ D := by ext z; simp [D]
    rw [he,hf,Measure.prod_prod,Measure.prod_prod,measure_univ,one_mul]
