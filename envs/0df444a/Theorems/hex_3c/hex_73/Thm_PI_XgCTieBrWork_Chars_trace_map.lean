-- Prove2me | Theorems.hex_3c.hex_73.Thm_PI_XgCTieBrWork_Chars_trace_map
-- name    : PI.XgCTieBrWork.Chars.trace_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:16:53.257729+00:00
-- url     : https://prove2.me/theorems/3c73a5f7-4787-55f7-8bd0-060d5d0d187d
-- title:
--   Chars: trace map
-- statement:
--   The Chars construction uses the trace map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IrreducibleFinrankOne/IrrOfFinrankOne.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IrreducibleFinrankOne/IrrOfFinrankOne.lean#L35-L37

import Mathlib
import Definitions.hex_1f.hex_b2.Def_Formalism_PeriodIntegrals_XgCTieBr
import Definitions.hex_8f.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleFinrankOne_IrrOfFinrankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
noncomputable section
open PI PI.XgCTieBrWork PI.XgCTieBrWork.Chars
variable {G : Type} [Group G]

theorem PI.XgCTieBrWork.Chars.trace_map {k k' : Type} [Field k] [Field k'] {n : ℕ} (f : k →+* k') (M : Matrix (Fin n) (Fin n) k) :
    Matrix.trace (M.map f) = f (Matrix.trace M) := by sorry
