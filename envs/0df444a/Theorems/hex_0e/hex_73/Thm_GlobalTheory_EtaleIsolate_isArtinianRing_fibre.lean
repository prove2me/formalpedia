-- Prove2me | Theorems.hex_0e.hex_73.Thm_GlobalTheory_EtaleIsolate_isArtinianRing_fibre
-- name    : GlobalTheory.EtaleIsolate.isArtinianRing_fibre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:04.632187+00:00
-- url     : https://prove2.me/theorems/0e73097c-0976-50f7-abd2-f2462359cea3
-- title:
--   Etale Isolate: is Artinian Ring fibre
-- statement:
--   The Etale Isolate construction uses the is Artinian Ring fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsolateMaximalAmongPrimesContainingEtale.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsolateMaximalAmongPrimesContainingEtale.lean#L32-L40

import Mathlib
import Definitions.hex_cb.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsolateMaximalAmongPrimesContainingEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EtaleIsolate

theorem GlobalTheory.EtaleIsolate.isArtinianRing_fibre (B D : Type*) [CommRing B] [CommRing D] [Algebra B D]
    [Algebra.Etale B D] (P : Ideal B) [P.IsMaximal] :
    IsArtinianRing (D ⧸ P.map (algebraMap B D)) := by sorry
