-- Prove2me | Theorems.hex_07.hex_9e.Thm_LateralTheory_DivDb_TangentIndexDvd_dAt_mul
-- name    : LateralTheory.DivDb.TangentIndexDvd.dAt_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:30.172929+00:00
-- url     : https://prove2.me/theorems/079e02f7-4471-54ba-9d35-18fefe3ed8cf
-- title:
--   Tangent Index Dvd: d At mul
-- statement:
--   The Tangent Index Dvd construction uses the d At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentIndexDvd.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentIndexDvd.lean#L19-L26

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

theorem LateralTheory.DivDb.TangentIndexDvd.dAt_mul (f g : MP C N) (x Y : Mat C N) :
    dAt (f * g) x Y = ev x f * dAt g x Y + ev x g * dAt f x Y := by sorry
