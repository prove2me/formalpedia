-- Prove2me | Theorems.hex_33.hex_b6.Thm_PI_ScalarPairDr_W_eq_zero_of_orth
-- name    : PI.ScalarPairDr.W.eq_zero_of_orth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:47:41.978199+00:00
-- url     : https://prove2.me/theorems/33b60c81-7bae-409a-aa64-8991fb0be856
-- title:
--   W: eq zero of orth
-- statement:
--   The W construction uses the eq zero of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarPairOrthogonal/XLeOrthXplus.lean#L208-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarPairOrthogonal/XLeOrthXplus.lean#L208-L247

import Mathlib
import Definitions.hex_cf.hex_c4.Def_Formalism_PeriodIntegrals_ScalarPairDr
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.ScalarPairDr PI.ScalarPairDr.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E} {r : ℕ} {T T' : E}

theorem PI.ScalarPairDr.W.eq_zero_of_orth (F : FlagG S r T) (F' : FlagG S r T') (hG : Gflag F F' ≠ 0) {x : S.V}
    (hx : x ∈ F.X) (ho : ∀ b, S.hT (F'.fvec b) x = 0) : x = 0 := by sorry
