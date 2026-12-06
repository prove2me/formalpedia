-- Prove2me | Theorems.hex_05.hex_c2.Thm_GlobalTheory_SphTheta_IntTranslate_leftSum_mul
-- name    : GlobalTheory.SphTheta.IntTranslate.leftSum_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:02:18.490218+00:00
-- url     : https://prove2.me/theorems/05c2a634-87a5-51d1-b0be-bb0a0b14e1c5
-- title:
--   Int Translate: left Sum mul
-- statement:
--   The Int Translate construction uses the left Sum mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumDiagOrderEqOfIntegralTranslateIndicatorRelati.lean#L252-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumDiagOrderEqOfIntegralTranslateIndicatorRelati.lean#L252-L254

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_29.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSymmetricElementaryDivisorsUnitary
import Definitions.hex_f2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumDiagOrderEqOfIntegralTranslateIndicatorRelati
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.IntTranslate
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {m : ℕ}

theorem GlobalTheory.SphTheta.IntTranslate.leftSum_mul {ι : Type} [Fintype ι] (c : ι → ℂ) (U : ι → GL (Fin m) L) {g : GL (Fin m) L}
    (hg : IsIntUnit g) (t : GL (Fin m) L) : leftSum c U (g * t) = leftSum c U t := by sorry
