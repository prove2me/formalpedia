-- Prove2me | Theorems.hex_1a.hex_68.Thm_GlobalTheory_PlaceTensorHeis_symplO_split
-- name    : GlobalTheory.PlaceTensorHeis.symplO_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:21:11.871708+00:00
-- url     : https://prove2.me/theorems/1a68c3b3-8427-5db1-9e0e-069cca87d677
-- title:
--   Place Tensor Heis: sympl O split
-- statement:
--   The Place Tensor Heis construction uses the sympl O split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergOperatorPureTensorPlaceByPlace.lean#L58-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergOperatorPureTensorPlaceByPlace.lean#L58-L78

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_b3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVacuaLocalFactorsStableHeisenbergAwayStatement
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CmAdeleIdempotentOfPlacePropertiesStatement
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitianStatement
import Definitions.hex_27.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilMatrixComponentAtPlaceMemCompletedLatticeStatement
import Definitions.hex_ec.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqSumWeilComponentsAddTwoSmulLatticeStatement
import Definitions.hex_25.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorPureTensorPlaceByPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceTensorHeis
open GlobalTheory.SplitScalar GlobalTheory.LatVac
variable {D : D7} {S T : HSp D}

theorem GlobalTheory.PlaceTensorHeis.symplO_split {P : Finset (Place D)} {w r w' r' : WO S T} (h : w = ∑ q ∈ P, wAt q w + r)
    (h' : w' = ∑ q ∈ P, wAt q w' + r') :
    symplO S T w w' = ∑ q ∈ P, symplO S T (wAt q w) (wAt q w') + symplO S T r r' := by sorry
