-- Prove2me | Theorems.hex_00.hex_13.Thm_GlobalTheory_ThetaAllChar_chiR_laws
-- name    : GlobalTheory.ThetaAllChar.chiR_laws
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:33:04.447329+00:00
-- url     : https://prove2.me/theorems/0013e1f5-7791-5cc7-85de-5a28aac6cc3f
-- title:
--   Theta All Char: chi R laws
-- statement:
--   The Theta All Char construction uses the chi R laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AeZeroOfSmall.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AeZeroOfSmall.lean#L55-L66

import Mathlib
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDescendPeriodicTrig
import Definitions.hex_72.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierCoeffMulCharConvAndHasDerivAt
import Definitions.hex_c1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanPeriodicIndepOfCovolumeOne
import Definitions.hex_86.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SetIntegralPosOfPeriodicNonneg
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
open GlobalTheory GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}

theorem GlobalTheory.ThetaAllChar.chiR_laws (hψ : IsCharAF D.host.F ψ) : (∀ a, Continuous (chiR ψ S T a)) ∧
    (∀ a x y, chiR ψ S T a (x + y) = chiR ψ S T a x * chiR ψ S T a y) ∧
    (∀ a b x, chiR ψ S T (a + b) x = chiR ψ S T a x * chiR ψ S T b x) ∧ (∀ x, chiR ψ S T 0 x = 1) ∧
    (∀ a x, ‖chiR ψ S T a x‖ = 1) ∧ ∀ x, (∀ a, chiR ψ S T a x = 1) ↔ x ∈ ratL T S := by sorry
