-- Prove2me | Theorems.hex_39.hex_63.Thm_GlobalTheory_Published_pseudoCoefficientUpq_of_hypotheses
-- name    : GlobalTheory.Published.pseudoCoefficientUpq_of_hypotheses
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:31:15.984771+00:00
-- url     : https://prove2.me/theorems/39634f2d-5155-5ec1-a8fc-7bd8a92f3cbb
-- title:
--   Published: pseudo Coefficient Upq of hypotheses
-- statement:
--   The Published construction uses the pseudo Coefficient Upq of hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PseudoCoefficientUnitaryPq.lean#L26-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PseudoCoefficientUnitaryPq.lean#L26-L42

import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleUnitaryAdmissible
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteCoefficientsAnalytic
import Definitions.hex_8e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CharacterRegularityFiniteLength
import Definitions.hex_e1.hex_c1.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientExistence
import Definitions.hex_4a.hex_2e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspidalOrbitalIntegrals
import Definitions.hex_0e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleUnitaryKFiniteStatement
import Definitions.hex_f7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IrreducibleAdmissibleFiniteLengthStatement
import Definitions.hex_f3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TemperedKFiniteCoefficientsStatement
import Definitions.hex_40.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudoCoefficientUnitaryPq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.pseudoCoefficientUpq_of_hypotheses (hUA : IrreducibleUnitaryAdmissible) (hKA : KFiniteCoefficientsAnalytic)
    (hCR : CharacterRegularityFiniteLength) (hPE : PseudoCoefficientExistence) (hCO : CuspidalOrbitalIntegrals) :
    PseudoCoefficientUpq := by sorry
