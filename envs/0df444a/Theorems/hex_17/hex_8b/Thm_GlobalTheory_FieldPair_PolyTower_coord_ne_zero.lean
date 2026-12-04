-- Prove2me | Theorems.hex_17.hex_8b.Thm_GlobalTheory_FieldPair_PolyTower_coord_ne_zero
-- name    : GlobalTheory.FieldPair.PolyTower.coord_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:53:21.198037+00:00
-- url     : https://prove2.me/theorems/178bc781-e595-5584-ad15-eb5d9c0a3ad6
-- title:
--   Poly Tower: coord ne zero
-- statement:
--   The Poly Tower construction uses the coord ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L72-L76

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]
open GlobalTheory.FieldPair.PolyTower
variable (R : Subring K) [IsLocalRing R] (r : ℕ)

theorem GlobalTheory.FieldPair.PolyTower.coord_ne_zero (i : Fin r) : coord R r i ≠ 0 := by sorry
