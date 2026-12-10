-- Prove2me | Theorems.hex_29.hex_e0.Thm_Helfgott_ramare_Gq_book
-- name    : Helfgott.ramare_Gq_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T16:00:51.592071+00:00
-- url     : https://prove2.me/theorems/29e00e1b-377c-5948-9cb0-d2cdcf3ea9e9
-- title:
--   Ramaré estimate G_q for leaf premises (regulator)
-- statement:
--   Ramaré's estimate [Ram95, Lemma 3.4], [H, (12.12)-(12.14)]: exists c in [1.3325822, 1.3325823] bounding |G_q(R) - (phi(q)/q)(log R + c + S_q)|. Common regulator for Phi2_reduce / Phi2_base / checkC2_suffices.
-- source:
--   calr3/ternary-goldbach Prelim, theorem ramare_Gq (GqP version, rfl-bridged to platform Gq).

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem ramare_Gq_book : ∃ c : ℝ, 1.3325822 ≤ c ∧ c ≤ 1.3325823 ∧ ∀ d : ℕ, 1 ≤ d → ∀ R : ℝ, 1 ≤ R →
    |Gq d R - (Nat.totient d / d) * (Real.log R + c + Sq d)| ≤ 7.284 * R ^ (-(1 / 3 : ℝ)) * f1q d := by sorry

end Helfgott
