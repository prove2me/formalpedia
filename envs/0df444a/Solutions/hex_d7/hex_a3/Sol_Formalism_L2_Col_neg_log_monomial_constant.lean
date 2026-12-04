-- Prove2me | solution 1 for Formalism.L2.Col.neg_log_monomial_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:13:35.30186+00:00
-- url     : https://prove2.me/submissions/617ae921-5855-4167-a2be-a1a797a98f4b

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_61.hex_fc.Def_Formalism_LocalToGlobal_Columns_FactorialSumLePowMulProd
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_bf.hex_59.Def_Formalism_LocalToGlobal_Columns_MultiFactorialEqTripleProd
import Theorems.hex_96.hex_24.Thm_Formalism_L2_Col_triangular_number_cast
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.L2.Forms
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {κ : ℕ} (lam : ι → DomWeight (κ + 1)) :
    -Real.log (monC lam) = ∑ τ, ((dW (lam τ) : ℝ) * Real.log ((κ : ℝ) + 1)
      + ((κ : ℝ) + 1) * (κ : ℝ) / 2 * Real.log (((lam τ).natW 0 : ℝ) + κ + 1)) := by
  unfold monC
  have hP : 0 < ∏ τ, (((lam τ).natW 0 : ℝ) + κ + 1) ^ ((κ + 1) * κ / 2) :=
    Finset.prod_pos fun τ _ => by positivity
  have hk : (0 : ℝ) < ((κ : ℝ) + 1) ^ (∑ τ, dW (lam τ)) := by positivity
  rw [Real.log_inv, neg_neg, Real.log_mul hk.ne' hP.ne', Real.log_pow, Real.log_prod (fun τ _ => by positivity),
    Finset.sum_add_distrib, Nat.cast_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Real.log_pow, triangular_number_cast]
end Formalism.L2.Col
