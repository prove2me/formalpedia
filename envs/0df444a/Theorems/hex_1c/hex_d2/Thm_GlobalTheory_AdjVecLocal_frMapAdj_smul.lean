-- Prove2me | Theorems.hex_1c.hex_d2.Thm_GlobalTheory_AdjVecLocal_frMapAdj_smul
-- name    : GlobalTheory.AdjVecLocal.frMapAdj_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:04:37.687037+00:00
-- url     : https://prove2.me/theorems/1cd25450-048c-58ad-820f-47fbb64e680d
-- title:
--   Adj Vec Local: fr Map Adj smul
-- statement:
--   The Adj Vec Local construction uses the fr Map Adj smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DefiniteThetaLiftLocalVector.lean#L195-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DefiniteThetaLiftLocalVector.lean#L195-L201

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitProjAdeleComponentChartProperties
import Definitions.hex_d8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentPrimeProjectionCorrespondence
import Definitions.hex_7a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DegreeOnePrimeReductionSplitPlaceDictionary
import Definitions.hex_63.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentBaseFunctionIdentityStatement
import Definitions.hex_1a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionSplitProductDatumIsPureTensorStatement
import Definitions.hex_e5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteThetaLiftLocalVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.AdjVecLocal
variable {D : D7}
variable (S T : HSp D) (βS : GL (Fin S.rank) (EAf D)) (βT : GL (Fin T.rank) (EAf D))

theorem GlobalTheory.AdjVecLocal.frMapAdj_smul (e : AE D) (x : WO S T) :
    frMapAdj S T βS βT (cA D e • x) = toEAf D e • frMapAdj S T βS βT x := by sorry
