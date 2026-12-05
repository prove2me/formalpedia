-- Prove2me | Theorems.hex_40.hex_f2.Thm_GlobalTheory_T_splitPlaceProjection_eq_zero_of_placeComponent_eq_zero
-- name    : GlobalTheory.T.splitPlaceProjection_eq_zero_of_placeComponent_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:36:22.790704+00:00
-- url     : https://prove2.me/theorems/40f2b647-08af-52ff-a40c-2f78e144180a
-- title:
--   T: split Place Projection eq zero of place Component eq zero
-- statement:
--   The T construction uses the split Place Projection eq zero of place Component eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitPlaceProjectionEqZeroOfPlaceComponentEqZeroStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitPlaceProjectionEqZeroOfPlaceComponentEqZeroStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceProjectionEqZeroOfPlaceComponentEqZero
import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_e9.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceProjectionEqZeroOfPlaceComponentEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.splitPlaceProjection_eq_zero_of_placeComponent_eq_zero : ∀ (L : Type) [Field L] [NumberField L] (s : ReciprocityTheory.Aut.SplitPlace L) (a : ReciprocityTheory.Aut.AL L), ReciprocityTheory.Aut.compAt L s.v a = 0 → s.proj a = 0 := by sorry
