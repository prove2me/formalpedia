-- Prove2me | Theorems.hex_12.hex_b7.Thm_LateralTheory_DivDb_TorusPtPf_pow_sys
-- name    : LateralTheory.DivDb.TorusPtPf.pow_sys
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:47:37.535558+00:00
-- url     : https://prove2.me/theorems/12b71f64-e7a6-5fa7-9fc5-1a74cfd36895
-- title:
--   Torus Pt Pf: pow sys
-- statement:
--   The Torus Pt Pf construction uses the pow sys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TorusPtPf.lean#L40-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TorusPtPf.lean#L40-L50

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_19.hex_46.Def_Development_EtaleCohomology_DivisorCycles_TorusPtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TorusPtPf
open LateralTheory.DivDb
variable {C : Type} [Field C] [CharZero C]

theorem LateralTheory.DivDb.TorusPtPf.pow_sys {N n : ℕ} {p : Fin n → Mat C N} (hp : Sys p) (e : Fin n → C) (k : ℕ) :
    (∑ i, e i • p i) ^ k = ∑ i, e i ^ k • p i := by sorry
