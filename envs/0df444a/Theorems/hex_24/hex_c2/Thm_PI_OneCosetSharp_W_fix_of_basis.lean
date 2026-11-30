-- Prove2me | Theorems.hex_24.hex_c2.Thm_PI_OneCosetSharp_W_fix_of_basis
-- name    : PI.OneCosetSharp.W.fix_of_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T08:20:44.291594+00:00
-- url     : https://prove2.me/theorems/24c23f99-0021-53f8-b79a-23be0966f118
-- title:
--   W: fix of basis
-- statement:
--   The W construction uses the fix of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/projection2/GaStep.lean#L32-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/projection2/GaStep.lean#L32-L55

import Definitions.hex_ab.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_projection2_MemFlagUnipotent
import Definitions.hex_2a.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_projection2_GaStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OneCosetSharp PI.OneCosetSharp.W
open Loc LocE
variable {k : Type} [Field k] {n c : ℕ}

theorem PI.OneCosetSharp.W.fix_of_basis (g : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k))
    (hga : ∀ i < c, g (eN k (n + c) (n + i)) = eN k (n + c) (n + i)) (w : Fin (n + c) → k)
    (hw : (XP : (Fin (n + c) → k) →ₗ[k] _) w = 0) : g w = w := by sorry
