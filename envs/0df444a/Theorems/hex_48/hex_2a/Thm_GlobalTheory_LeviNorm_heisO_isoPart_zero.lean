-- Prove2me | Theorems.hex_48.hex_2a.Thm_GlobalTheory_LeviNorm_heisO_isoPart_zero
-- name    : GlobalTheory.LeviNorm.heisO_isoPart_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:12:18.289928+00:00
-- url     : https://prove2.me/theorems/482a3c76-195f-5982-b225-a7194bd175a4
-- title:
--   Levi Norm: heis O iso Part zero
-- statement:
--   The Levi Norm construction uses the heis O iso Part zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviElementScalesRestrictionNormSqAbsDet.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviElementScalesRestrictionNormSqAbsDet.lean#L28-L34

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_f6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PhaseApply
import Definitions.hex_43.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsotropicDualFrameOfSplitEmbedding
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_bc.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelParsevalThetaInnerProductStatement
import Definitions.hex_6c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsConstSqNormTwoHaarFundamentalDomainsStatement
import Definitions.hex_89.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionPeriodicNormFiniteSqIntegralStatement
import Definitions.hex_c7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticHalfIsotropicPartsAddSelfEqTraceStatement
import Definitions.hex_0d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedNormSqFourierEqIsotropicMatrixCoeffStatement
import Definitions.hex_c8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionIsotropicPartHomOfFrameMulStatement
import Definitions.hex_bd.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumTransportsHeisenbergMatrixCoeffsStatement
import Definitions.hex_38.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIdeleAbsDetUnitaryAdelicEqOneStatement
import Definitions.hex_fc.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralLeviPhaseChangeOfVariablesStatement
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOfLeviPhaseCharacterIntegralsEqStatement
import Definitions.hex_73.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviElementScalesRestrictionNormSqAbsDet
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
open GlobalTheory GlobalTheory.LeviNorm
variable {D : D7}

theorem GlobalTheory.LeviNorm.heisO_isoPart_zero (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) {r : ℕ}
    (C' : Matrix (Fin V.rank) (Fin r) D.host.E) (F : WO V W → ℂ) :
    heisO ψ V W (GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.isoPart V W C' 0) F = F := by sorry
