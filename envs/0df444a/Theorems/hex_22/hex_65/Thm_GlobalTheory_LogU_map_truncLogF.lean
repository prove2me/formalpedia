-- Prove2me | Theorems.hex_22.hex_65.Thm_GlobalTheory_LogU_map_truncLogF
-- name    : GlobalTheory.LogU.map_truncLogF
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:01:25.71215+00:00
-- url     : https://prove2.me/theorems/2265a967-aa6e-4a22-97f0-5ffbaafb48fc
-- title:
--   Log U: map trunc Log F
-- statement:
--   The Log U construction uses the map trunc Log F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalLogDefect.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalLogDefect.lean#L10-L12

import Mathlib
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogU

theorem GlobalTheory.LogU.map_truncLogF {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (n : ℕ) (u : R) :
    f (truncLogF n u) = truncLogF n (f u) := by sorry
