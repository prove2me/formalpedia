-- Prove2me | Theorems.hex_24.hex_25.Thm_QH_thin
-- name    : QH.thin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T03:13:50.790145+00:00
-- url     : https://prove2.me/theorems/24250197-b186-4901-aaa9-54ee45a56a83
-- title:
--   QH: thin
-- statement:
--   The QH construction uses the thin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/MeanSquareBounds/Thin.lean#L10-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/MeanSquareBounds/Thin.lean#L10-L49

import Definitions.hex_ed.hex_e9.Def_Development_AutomorphicArithmetic_MeanSquareBounds_PrimeSetTwoBounds
import Definitions.hex_95.hex_0c.Def_Development_AutomorphicArithmetic_MeanSquareBounds_GIntegral
import Definitions.hex_16.hex_06.Def_Development_AutomorphicArithmetic_MeanSquareBounds_PsiThin
import Definitions.hex_ab.hex_af.Def_Development_AutomorphicArithmetic_MeanSquareBounds_IntThin
import Definitions.hex_88.hex_65.Def_Development_AutomorphicArithmetic_MeanSquareBounds_Thin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.HermitianLattices.ZeroFreeRegionGL2 Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
open QH

theorem QH.thin :
    ∀ ε A c c₀ : ℝ, 0 < ε → 0 < A → 0 < c → 0 < c₀ → ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      Real.log N ≤ A * x ^ (ε / 5) * Real.log x ^ 2 → (χ ^ 2 = 1 → χ ≠ 1 → NoExc c₀ χ) →
      ∀ y : ℝ, Real.exp (x ^ (ε / 3)) / 3 ≤ y → ‖G0 χ y‖ ≤ y * Real.exp (-(c * x ^ (ε / 8))) := by sorry
