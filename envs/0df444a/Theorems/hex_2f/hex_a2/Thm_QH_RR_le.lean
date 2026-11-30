-- Prove2me | Theorems.hex_2f.hex_a2.Thm_QH_RR_le
-- name    : QH.RR_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T09:06:00.695872+00:00
-- url     : https://prove2.me/theorems/2fa2894b-721f-5b89-b747-3fcb73142b74
-- title:
--   QH: RR le
-- statement:
--   The QH construction uses the RR le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/MeanSquareBounds/RRLe.lean#L9-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/MeanSquareBounds/RRLe.lean#L9-L99

import Definitions.hex_ed.hex_e9.Def_Development_AutomorphicArithmetic_MeanSquareBounds_PrimeSetTwoBounds
import Definitions.hex_09.hex_67.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqDiagA
import Definitions.hex_7d.hex_d8.Def_Development_AutomorphicArithmetic_MeanSquareBounds_SumMinLeDiv
import Definitions.hex_04.hex_39.Def_Development_AutomorphicArithmetic_MeanSquareBounds_RRLe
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

theorem QH.RR_le :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 3 ≤ y → ∀ (N m₀ : ℕ) (w : ℝ), 1 ≤ w →
      (∀ p : ℕ, p.Prime → p ∣ m₀ → p ≤ N → (p : ℝ) ≤ w) → RR (cN y) m₀ N ≤ C * (Real.sqrt y + w * Real.log y) := by sorry
