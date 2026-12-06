-- Prove2me | Theorems.hex_03.hex_98.Thm_GlobalTheory_VolBr_log_ncard_ball_one_eventually_ge
-- name    : GlobalTheory.VolBr.log_ncard_ball_one_eventually_ge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:10:35.726298+00:00
-- url     : https://prove2.me/theorems/03985c64-8263-5532-8038-57ebeb150a64
-- title:
--   Vol Br: log ncard ball one eventually ge
-- statement:
--   The Vol Br construction uses the log ncard ball one eventually ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyLogNcardSeminormBallOneGe.lean#L42-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyLogNcardSeminormBallOneGe.lean#L42-L90

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_61.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSeminormBallMulLeConvexityStatement
import Definitions.hex_88.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyLogNcardSeminormBallOneGe
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.VolBr
open GlobalTheory GlobalTheory.VolBr

theorem GlobalTheory.VolBr.log_ncard_ball_one_eventually_ge : ∀ (G : Type) [AddCommGroup G] (Λ : ℕ → AddSubgroup G)
    (B : ℕ → ℝ → Set G) (d : ℕ), 0 < d → (∀ m, IsBallFam (Λ m) (B m)) → (∀ m R, (B m R).Finite) →
    ∀ α β t₀ : ℝ, (∀ t, t₀ ≤ t → Tendsto (fun m : ℕ => Real.log ((B m (Real.exp (t * m))).ncard : ℝ) /
      (m : ℝ) ^ d) atTop (𝓝 (α + β * t))) → ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      (α - ε) * (m : ℝ) ^ d ≤ Real.log ((B m 1).ncard : ℝ) := by sorry
