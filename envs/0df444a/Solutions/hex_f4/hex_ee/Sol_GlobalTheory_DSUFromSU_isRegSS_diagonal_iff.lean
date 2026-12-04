-- Prove2me | solution 1 for GlobalTheory.DSUFromSU.isRegSS_diagonal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:25:46.603832+00:00
-- url     : https://prove2.me/submissions/6d80473d-0cd3-4b5a-adcd-8fb04e5e4d4d

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsGlobalCharDetPow
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraPermute
import Definitions.hex_e9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraParameterDescent
import Definitions.hex_16.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCharFnExt
import Definitions.hex_e9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesCharacterOfParameter
import Theorems.hex_ef.hex_d5.Thm_GlobalTheory_DSSU_exists_isHaarMeasure_SUJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.HCChar GlobalTheory.SUChar GlobalTheory.Published
open GlobalTheory.Orb (ujMat ujRep IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset IsParS IsParU IsHCS IsHCU Ext exists_isHaarMeasure_SUJ)
open GlobalTheory.DSId (IsHCDS)
open GlobalTheory.SqIntSU (scalarMul unitScalar)
open GlobalTheory GlobalTheory.DSUFromSU
variable {n : ℕ}
namespace GlobalTheory.DSUFromSU
theorem _root_.solution (d : Fin n → ℂ) : IsRegSS (diagonal d) ↔ Function.Injective d := by
  rw [IsRegSS, charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
end GlobalTheory.DSUFromSU
