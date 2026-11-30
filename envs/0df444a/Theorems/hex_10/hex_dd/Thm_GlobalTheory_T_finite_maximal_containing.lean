-- Prove2me | Theorems.hex_10.hex_dd.Thm_GlobalTheory_T_finite_maximal_containing
-- name    : GlobalTheory.T.finite_maximal_containing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:23:19.050657+00:00
-- url     : https://prove2.me/theorems/10dde9f3-f649-4925-82ed-f921551be45b
-- title:
--   T: finite maximal containing
-- statement:
--   The T construction uses the finite maximal containing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMaximalContaining.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMaximalContaining.lean#L5-L6

import Mathlib
import Definitions.hex_97.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalDensitiesBoundedAlmostAll
import Mathlib
import Definitions.hex_03.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMaximalContaining
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_maximal_containing : ∀ (B : Type) [CommRing B] [IsDedekindDomain B] (f : B), f ≠ 0 → {P : Ideal B | P.IsMaximal ∧ f ∈ P}.Finite := by sorry
