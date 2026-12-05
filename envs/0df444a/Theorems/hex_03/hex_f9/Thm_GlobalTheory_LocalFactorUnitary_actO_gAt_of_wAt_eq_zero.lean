-- Prove2me | Theorems.hex_03.hex_f9.Thm_GlobalTheory_LocalFactorUnitary_actO_gAt_of_wAt_eq_zero
-- name    : GlobalTheory.LocalFactorUnitary.actO_gAt_of_wAt_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T21:03:26.567554+00:00
-- url     : https://prove2.me/theorems/03f9a306-88dd-5537-9f31-199185cc6fbb
-- title:
--   Local Factor Unitary: act O g At of w At eq zero
-- statement:
--   The Local Factor Unitary construction uses the act O g At of w At eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalFactorStableUnitaryGroupsAtPlace.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalFactorStableUnitaryGroupsAtPlace.lean#L17-L26

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_ec.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryComponentAtPlaceLawsStatement
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CmAdeleIdempotentOfPlacePropertiesStatement
import Definitions.hex_27.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilMatrixComponentAtPlaceMemCompletedLatticeStatement
import Definitions.hex_13.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfAeFundamentalDomain
import Definitions.hex_16.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFactorStableUnitaryGroupsAtPlace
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
open GlobalTheory GlobalTheory.LocalFactorUnitary
variable {D : D7}

theorem GlobalTheory.LocalFactorUnitary.actO_gAt_of_wAt_eq_zero (S T : HSp D) (p : Place D) (g : GA D S) (h : GA D T) (u : WO S T)
    (hu : wAt p u = 0) : actO S T (gAt S p g) (gAt T p h) u = u := by sorry
