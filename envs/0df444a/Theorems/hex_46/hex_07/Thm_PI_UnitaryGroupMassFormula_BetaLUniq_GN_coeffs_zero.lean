-- Prove2me | Theorems.hex_46.hex_07.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_coeffs_zero
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.GN.coeffs_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:32:28.990805+00:00
-- url     : https://prove2.me/theorems/4607e7e8-cf1f-5fae-ba3c-73574d5f1b82
-- title:
--   GN: coeffs zero
-- statement:
--   The GN construction uses the coeffs zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/GramNondeg.lean#L137-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/GramNondeg.lean#L137-L181

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.GN
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.UnitaryGroupMassFormula.BetaLUniq.GN.coeffs_zero {T T' : E} (F : FlagG S r T) (F' : FlagG S r T') (c c' : Fin (r + 1) → E)
    (w : S.V) (hw : w = ∑ a, c a • F.fvec a + ∑ b, c' b • F'.fvec b)
    (h1 : ∀ a, S.hT (F.fvec a) w = 0) (h2 : ∀ b, S.hT (F'.fvec b) w = 0)
    (hG : Gflag F F' ≠ 0) : c = 0 ∧ c' = 0 := by sorry
