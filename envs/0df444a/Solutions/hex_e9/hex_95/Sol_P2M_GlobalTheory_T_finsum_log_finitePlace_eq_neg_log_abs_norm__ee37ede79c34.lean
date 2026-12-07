-- Prove2me | solution 1 for P2M_GlobalTheory_T_finsum_log_finitePlace_eq_neg_log_abs_norm__ee37ede79c34
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T19:02:03.532487+00:00
-- url     : https://prove2.me/submissions/b9ce8a02-4108-4c31-bf93-387bf5b2ad4f

import Mathlib
import Definitions.hex_15.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLogFinitePlaceEqNegLogAbsNorm
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLogFinitePlaceEqNegLogAbsNormStatement
import Theorems.hex_e2.hex_d8.Thm_GlobalTheory_ProdFormula_finsum_log_finitePlace_eq_neg_log_abs_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (δ : F), δ ≠ 0 → ∑ᶠ q : FinitePlace F, Real.log (q δ) = -Real.log |((Algebra.norm ℚ δ : ℚ) : ℝ)| := by
  first | exact @GlobalTheory.ProdFormula.finsum_log_finitePlace_eq_neg_log_abs_norm | exact GlobalTheory.ProdFormula.finsum_log_finitePlace_eq_neg_log_abs_norm | (intros; apply GlobalTheory.ProdFormula.finsum_log_finitePlace_eq_neg_log_abs_norm <;> assumption)
end _root_.GlobalTheory.T
