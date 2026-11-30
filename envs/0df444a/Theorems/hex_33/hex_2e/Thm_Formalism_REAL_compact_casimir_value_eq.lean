-- Prove2me | Theorems.hex_33.hex_2e.Thm_Formalism_REAL_compact_casimir_value_eq
-- name    : Formalism.REAL.compact_casimir_value_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T10:22:20.368672+00:00
-- url     : https://prove2.me/theorems/332e5f6d-4611-4241-a65e-f79c27d84ac3
-- title:
--   REAL: compact casimir value eq
-- statement:
--   The REAL construction uses the compact casimir value eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RealPlaceAnalysis/RealPlaceTaylor/CompactCasimirHighestWeight.lean#L323-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RealPlaceAnalysis/RealPlaceTaylor/CompactCasimirHighestWeight.lean#L323-L357

import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_53.hex_32.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactCasimirHighestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open Finset
noncomputable section
open Formalism Formalism.REAL
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ} {ε : Fin n → Bool}
  {F : Fin n → Fin n → Module.End ℂ V}

theorem Formalism.REAL.compact_casimir_value_eq (μ : Fin n → ℝ) :
    (∑ a, ∑ b, (if ε a = ε b then (if a = b then μ a ^ 2 else if a < b then μ a - μ b else 0)
      else 0 : ℝ)) = ckv ε μ := by sorry
