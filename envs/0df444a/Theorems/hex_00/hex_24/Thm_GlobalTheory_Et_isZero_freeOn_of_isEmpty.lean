-- Prove2me | Theorems.hex_00.hex_24.Thm_GlobalTheory_Et_isZero_freeOn_of_isEmpty
-- name    : GlobalTheory.Et.isZero_freeOn_of_isEmpty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:48:29.053864+00:00
-- url     : https://prove2.me/theorems/0024a400-57e9-585f-99f2-f161b620b5ab
-- title:
--   Et: is Zero free On of is Empty
-- statement:
--   The Et construction uses the is Zero free On of is Empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SubsingletonObjOfIsEmpty.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SubsingletonObjOfIsEmpty.lean#L17-L33

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_95.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubsingletonObjOfIsEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.Et
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

theorem GlobalTheory.Et.isZero_freeOn_of_isEmpty (X : Scheme.{0}) [IsEmpty X] : IsZero ((freeOn R).obj X) := by sorry
