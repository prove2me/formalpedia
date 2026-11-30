-- Prove2me | Theorems.hex_03.hex_6f.Thm_LateralTheory_DivDb_TangentIndexDvd_mem_img
-- name    : LateralTheory.DivDb.TangentIndexDvd.mem_img
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:49:23.677732+00:00
-- url     : https://prove2.me/theorems/036f6c8d-eee3-4b25-add3-bd25f5225bc9
-- title:
--   Tangent Index Dvd: mem img
-- statement:
--   The Tangent Index Dvd construction uses the mem img property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentIndexDvd.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentIndexDvd.lean#L28-L30

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_31.hex_37.Def_Development_EtaleCohomology_DivisorCycles_TangentIndexDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb
open LateralTheory.DivDb.TangentIndexDvd
variable {C : Type} [Field C] {N : ℕ}

theorem LateralTheory.DivDb.TangentIndexDvd.mem_img {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin N) C) (U : Subgroup Γ) (x : Mat C N) :
    x ∈ img ρ U ↔ ∃ u ∈ U, ((ρ u : GL (Fin N) C) : Mat C N) = x := by sorry
