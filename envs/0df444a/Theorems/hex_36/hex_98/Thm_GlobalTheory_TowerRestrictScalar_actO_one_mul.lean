-- Prove2me | Theorems.hex_36.hex_98.Thm_GlobalTheory_TowerRestrictScalar_actO_one_mul
-- name    : GlobalTheory.TowerRestrictScalar.actO_one_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:21:35.159489+00:00
-- url     : https://prove2.me/theorems/3698a3b5-068c-5873-9b28-ebdb2b23b484
-- title:
--   Tower Restrict Scalar: act O one mul
-- statement:
--   The Tower Restrict Scalar construction uses the act O one mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittTowerRestrictionIntertwinesWeilUpToCharacter.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittTowerRestrictionIntertwinesWeilUpToCharacter.lean#L69-L71

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_07.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionEqUnitSmulOfDiagonalCoefficientEq
import Definitions.hex_b8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionScalarProductPreservedIsometry
import Definitions.hex_4b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaThetaFunctionsOrientedPair
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_b2.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralLeftMulUnitaryMatrixAddHaarStatement
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedThetaCoefficientEqIsotropicIntegralStatement
import Definitions.hex_6a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionIntertwinesWeilUpToCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TowerRestrictScalar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}

theorem GlobalTheory.TowerRestrictScalar.actO_one_mul (S T : HSp D) (h k : GA D T) (x : WO S T) :
    actO S T 1 h (actO S T 1 k x) = actO S T 1 (h * k) x := by sorry
