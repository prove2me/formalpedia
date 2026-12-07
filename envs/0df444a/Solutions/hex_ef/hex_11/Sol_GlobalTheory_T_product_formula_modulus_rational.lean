-- Prove2me | solution 1 for GlobalTheory.T.product_formula_modulus_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:48.292556+00:00
-- url     : https://prove2.me/submissions/047d12d5-f8a3-40d3-8847-2806fbb0f54a

import Mathlib
import Definitions.hex_f2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaModulusRational
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_8b.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaModulusRationalStatement
import Theorems.hex_1e.hex_7d.Thm_GlobalTheory_CompanionTheory_RatProdFormula_product_formula_half


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ α : ℚˣ, (Function.mulSupport fun v : Pl => mp (Ad3.R.lc v (pri α)) (1 / 2)).Finite ∧
  (∏ᶠ v : Pl, mp (Ad3.R.lc v (pri α)) (1 / 2)) * ((|(α : ℝ)| : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 1 := by
  first | exact @GlobalTheory.CompanionTheory.RatProdFormula.product_formula_half | exact GlobalTheory.CompanionTheory.RatProdFormula.product_formula_half | (intros; apply GlobalTheory.CompanionTheory.RatProdFormula.product_formula_half <;> assumption)
end _root_.GlobalTheory.T
