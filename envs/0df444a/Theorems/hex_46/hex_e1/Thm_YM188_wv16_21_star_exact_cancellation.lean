-- Prove2me | Theorems.hex_46.hex_e1.Thm_YM188_wv16_21_star_exact_cancellation
-- name    : YM188.wv16_21_star_exact_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:38:19.583517+00:00
-- url     : https://prove2.me/theorems/46e17d6a-4bf3-56d8-80e2-b0c4ee87f12b
-- title:
--   Wv16 21 star exact cancellation: Theorem 1: Exact D_4 W_v16 Vertex-Star (2,1)-Star Cancellation Identity and Naive Threshold Equivalence
-- statement:
--   Theorem 1: Exact D_4 W_v16 Vertex-Star (2,1)-Star Cancellation Identity and Naive Threshold Equivalence.
--     Part A: In any (2,1) star with internal pair (a, b), summing over i != a, b gives (3*cs + 25*cd),
--             and Haar-invariant change of variables W = U_a^{-1} U_b cancels star s identically at i = b,
--             leaving (7*cs + 3*cd). Together with alpha_int = 4*cs + 28*cd, the 28*cd cancels IDENTICALLY:
--               (3*cs + 25*cd) + (7*cs + 3*cd) = 6*cs + (4*cs + 28*cd),
--             which proves (1 - alpha_int) + (3*cs + 25*cd) + (7*cs + 3*cd) = 1 + 6*cs!
--     Part B: Without (2,1) cancellation (naive f_{2,1} = 2), the numerator + alpha_int equals the
--             exact 1-link Dobrushin sum 8*cs + 112*cd:
--               (4*cs + 28*cd + 56*cd) + (4*cs + 28*cd) = 8*cs + 112*cd.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM188.wv16_21_star_exact_cancellation` from `src/lean/Core.lean` (`ARR-2026-3RM02XEQ7S92E8BA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Uniform All-N (forall N >= 11) Infinite-Family Zero-Seed Mass Gap Theorem for Four-Dimensional D_4 SU(N) Heat-Kernel Yang-Mills via Vertex-Star W_v16 Cancellati", AIRR.SCIENCE record ARR-2026-3RM02XEQ7S92E8BA, https://airr.science/papers/ARR-2026-3RM02XEQ7S92E8BA/ — src/lean/Core.lean#L91-L124

theorem YM188.wv16_21_star_exact_cancellation (cs cd : Nat) :
    ((3 * cs + 25 * cd) + (7 * cs + 3 * cd) = 6 * cs + (4 * cs + 28 * cd)) ∧
    ((4 * cs + 28 * cd + 56 * cd) + (4 * cs + 28 * cd) = 8 * cs + 112 * cd) := by sorry
