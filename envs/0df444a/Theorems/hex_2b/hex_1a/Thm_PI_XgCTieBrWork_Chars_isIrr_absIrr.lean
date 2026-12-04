-- Prove2me | Theorems.hex_2b.hex_1a.Thm_PI_XgCTieBrWork_Chars_isIrr_absIrr
-- name    : PI.XgCTieBrWork.Chars.isIrr_absIrr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:19:29.993689+00:00
-- url     : https://prove2.me/theorems/2b1ace82-b716-5ed4-85cc-35253fbebfe3
-- title:
--   Chars: is Irr abs Irr
-- statement:
--   The Chars construction uses the is Irr abs Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IrreducibleFinrankOne/IrrOfFinrankOne.lean#L146-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IrreducibleFinrankOne/IrrOfFinrankOne.lean#L146-L170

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

theorem PI.XgCTieBrWork.Chars.isIrr_absIrr [Fintype G] {K : Type} [Field K] (σ : K →+* ℂ) (hB : PI.XgNamed.BrauerSplit) (z : K)
    (hz : IsPrimitiveRoot z (Fintype.card G)) {χc : G → ℂ} (hc : Formalism.L2.NT.IsIrrChar χc) :
    ∃ χ : G → K, Formalism.L2.DIV.IsAbsIrrChar χ ∧ (fun x => σ (χ x)) = χc := by sorry
