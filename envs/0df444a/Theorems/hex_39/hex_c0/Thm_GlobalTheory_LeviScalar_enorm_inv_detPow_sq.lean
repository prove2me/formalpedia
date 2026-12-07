-- Prove2me | Theorems.hex_39.hex_c0.Thm_GlobalTheory_LeviScalar_enorm_inv_detPow_sq
-- name    : GlobalTheory.LeviScalar.enorm_inv_detPow_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:08:14.864047+00:00
-- url     : https://prove2.me/theorems/39c098d8-774e-5e2a-a40b-86fe598a0b4a
-- title:
--   Levi Scalar: enorm inv det Pow sq
-- statement:
--   The Levi Scalar construction uses the enorm inv det Pow sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrictionWittTowerIntertwinesLeviWeilRep.lean#L72-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrictionWittTowerIntertwinesLeviWeilRep.lean#L72-L89

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_df.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviElementScalesRestrictionNormSqAbsDetStatement
import Definitions.hex_26.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionDownWittTowerSurjectiveStatement
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_4b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaThetaFunctionsOrientedPair
import Definitions.hex_f5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionEqZeroOfMeanSquareZero
import Definitions.hex_bd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionsSquareIntegrableHeisenbergUnitary
import Definitions.hex_22.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictionWittTowerIntertwinesLeviWeilRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped GlobalTheory.MixModel
open GlobalTheory GlobalTheory.LeviScalar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition

theorem GlobalTheory.LeviScalar.enorm_inv_detPow_sq {t : ℕ} (a : GL (Fin t) (AE D)) (n : ℕ) :
    ‖((GlobalTheory.IndefiniteRowSideFullHecke.WittDecompositions.detPow a n : ℂ))⁻¹‖ₑ ^ 2 *
      (GlobalTheory.Doubling.absE D.host.F D.host.E (Matrix.GeneralLinearGroup.det a) : ENNReal) ^ n = 1 := by sorry
