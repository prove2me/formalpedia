-- Prove2me | Theorems.hex_43.hex_72.Thm_UpperTheory_kvalGe_of_norm_mfact_mul_coeff_le
-- name    : UpperTheory.kvalGe_of_norm_mfact_mul_coeff_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:20:11.031655+00:00
-- url     : https://prove2.me/theorems/4372349c-ee7c-5e8a-afb2-0e54e68b0443
-- title:
--   Upper Theory: kval Ge of norm mfact mul coeff le
-- statement:
--   The Upper Theory construction uses the kval Ge of norm mfact mul coeff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/KvalGeOfNormMfactMulCoeffLe.lean#L98-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/KvalGeOfNormMfactMulCoeffLe.lean#L98-L119

import Mathlib
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_75.hex_5a.Def_Formalism_GaussJetBounds_Statement
import Definitions.hex_19.hex_46.Def_Development_AutomorphicArithmetic_OrbitLabellings_KvalGeOfNormMfactMulCoeffLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open UpperTheory.ColumnLengthWeights

theorem UpperTheory.kvalGe_of_norm_mfact_mul_coeff_le :
    ∀ (l : ℕ) [Fact l.Prime] (Lt : Type) [Fintype Lt] [DecidableEq Lt] (N0 N1 : ℕ) (nu : Lt → YoungDiagram)
    (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) (B : ℝ),
    (∀ κ : Lt × Fin N0 × Fin N1 →₀ ℕ, (∀ t, ∑ ab : Fin N0 × Fin N1, κ (t, ab) = (nu t).cells.card) →
      ‖((Formalism.DworkPowerSeriesWeights.mfact κ : ℕ) : ℂ_[l]) * MvPowerSeries.coeff κ Th‖ ≤ (l : ℝ) ^ (-B)) →
    Formalism.MainNotions.product_zeroth_first_parts.KvalGe N0 N1 l nu Th B := by sorry
