-- Prove2me | Theorems.hex_44.hex_7e.Thm_LateralTheory_DivDb_SepPolyProof_ev_disc
-- name    : LateralTheory.DivDb.SepPolyProof.ev_disc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:47:40.147877+00:00
-- url     : https://prove2.me/theorems/447e0e73-6616-577e-9501-eaf81e884907
-- title:
--   Sep Poly Proof: ev disc
-- statement:
--   The Sep Poly Proof construction uses the ev disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/SepPolyProof.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/SepPolyProof.lean#L16-L21

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_a5.hex_8d.Def_Development_EtaleCohomology_DivisorCycles_SepPolyProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.SepPolyProof

theorem LateralTheory.DivDb.SepPolyProof.ev_disc {C : Type} [Field C] [CharZero C] {n : ℕ} (x : Mat C n) :
    ev x (disc C n) = resultant x.charpoly (derivative x.charpoly) := by sorry
