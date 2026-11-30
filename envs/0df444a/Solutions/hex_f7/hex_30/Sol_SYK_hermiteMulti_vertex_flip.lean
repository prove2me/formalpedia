-- Prove2me | solution 1 for SYK.hermiteMulti_vertex_flip
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:03:58.524997+00:00
-- url     : https://prove2.me/submissions/169ccf72-bbfe-4b3c-93e5-9c3ca936ac13

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Theorems.hex_3f.hex_24.Thm_SYK_GaussianChaos_hermite_aeval_sign
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK
namespace SYK
theorem _root_.solution {N q : ℕ} (α : InteractionIndex N q → ℕ)
    (x : Fin N) (hx : Odd (∑ I with x ∈ I.1, α I))
    (g : InteractionIndex N q → ℝ) :
    hermiteMulti α (fun I => (if x ∈ I.1 then -1 else 1) * g I) =
      -hermiteMulti α g := by
  classical
  let c : InteractionIndex N q → ℝ := fun I => if x ∈ I.1 then -1 else 1
  have hc : ∀ I, c I = 1 ∨ c I = -1 := fun I => by
    by_cases h : x ∈ I.1 <;> simp [c, h]
  simp only [hermiteMulti]
  change (∏ I, Polynomial.aeval (c I * g I) (Polynomial.hermite (α I))) =
    -(∏ I, Polynomial.aeval (g I) (Polynomial.hermite (α I)))
  simp only [fun I => hermite_aeval_sign (α I) (c I) (g I) (hc I)]
  rw [Finset.prod_mul_distrib]
  have hsign : ∏ I, c I ^ α I = -1 := by
    have h1 : ∀ I, c I ^ α I = (-1 : ℝ) ^ (if x ∈ I.1 then α I else 0) := fun I => by
      by_cases h : x ∈ I.1 <;> simp [c, h]
    simp only [h1]
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_filter, hx.neg_one_pow]
  rw [hsign, neg_one_mul]
end SYK
