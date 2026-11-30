-- Prove2me | Theorems.hex_1d.hex_3d.Thm_PI_OneCosetSharp_W_P2_allow_col_lt
-- name    : PI.OneCosetSharp.W.P2.allow_col_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T08:16:09.062946+00:00
-- url     : https://prove2.me/theorems/1d3d4735-e726-4043-9598-23a50dcb0312
-- title:
--   P2: allow col lt
-- statement:
--   The P2 construction uses the allow col lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/projection2/AllowColLt.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/projection2/AllowColLt.lean#L11-L13

import Definitions.hex_57.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_projection2_KappaZero
import Definitions.hex_72.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_projection2_AllowColLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI.OneCosetSharp PI.OneCosetSharp.Loc PI.OneCosetSharp.LocE
noncomputable section
open PI PI.OneCosetSharp PI.OneCosetSharp.W PI.OneCosetSharp.W.P2

theorem PI.OneCosetSharp.W.P2.allow_col_lt {k₀ m t N p q : ℕ} (hq : q < k₀ + m - 1) (h : Allow k₀ m t N p q) : p < k₀ + m - 1 := by sorry
