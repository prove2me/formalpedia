-- Prove2me | Theorems.hex_39.hex_dd.Thm_YM188_weyl_product_tail_identities
-- name    : YM188.weyl_product_tail_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:38:37.452942+00:00
-- url     : https://prove2.me/theorems/39dd2997-d977-53a1-bfa1-de867b2cdc93
-- title:
--   Weyl product tail identities: Theorem 4: Exact Cleared-Denominator Geometric Product Bounds for B0_rem (Weyl Product Tail)
-- statement:
--   Theorem 4: Exact Cleared-Denominator Geometric Product Bounds for B0_rem (Weyl Product Tail).
--     Let u = p / q with 0 <= p < q, and set d = q - p so q = d + p (with d, p : Nat).
--     Part A (r = 1, N-1 factor 1/(1 - u)^2 <= 1 + 2*u + 3*u^2/(1 - u)^2):
--       Cleared by q^3 = (d + p)^3:
--         d^2 * (q + 2*p) + 3 * p^2 * q = q^3 + 2 * p^3  (strict excess 2*p^3 >= 0!).
--     Part B (r = 2, 3 factors 1/(1 - u)^2 <= 1 + 2*u/(1 - u)^2):
--       Cleared by q^2 = (d + p)^2:
--         d^2 + 2 * p * q = q^2 + p^2  (strict excess p^2 >= 0!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM188.weyl_product_tail_identities` from `src/lean/Core.lean` (`ARR-2026-3RM02XEQ7S92E8BA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Uniform All-N (forall N >= 11) Infinite-Family Zero-Seed Mass Gap Theorem for Four-Dimensional D_4 SU(N) Heat-Kernel Yang-Mills via Vertex-Star W_v16 Cancellati", AIRR.SCIENCE record ARR-2026-3RM02XEQ7S92E8BA, https://airr.science/papers/ARR-2026-3RM02XEQ7S92E8BA/ — src/lean/Core.lean#L223-L362

theorem YM188.weyl_product_tail_identities (d p : Nat) :
    (d * d * ((d + p) + 2 * p) + 3 * p * p * (d + p) = (d + p) * (d + p) * (d + p) + 2 * p * p * p) ∧
    (d * d + 2 * p * (d + p) = (d + p) * (d + p) + p * p) := by sorry
