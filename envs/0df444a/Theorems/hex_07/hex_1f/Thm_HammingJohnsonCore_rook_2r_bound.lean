-- Prove2me | Theorems.hex_07.hex_1f.Thm_HammingJohnsonCore_rook_2r_bound
-- name    : HammingJohnsonCore.rook_2r_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:25:54.638703+00:00
-- url     : https://prove2.me/theorems/071fbb38-bf06-5901-8dfd-979ed88ce16e
-- title:
--   Rook 2r bound: 6. Rook H(2, q) (q >= 4): 2*(2*(q-1)+1) <= q^2 and D^Q(H(2,q)) multiplicity sum
-- statement:
--   6. Rook H(2, q) (q >= 4): 2*(2*(q-1)+1) <= q^2 and D^Q(H(2,q)) multiplicity sum.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HammingJohnsonCore.rook_2r_bound` from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L121-L125

theorem HammingJohnsonCore.rook_2r_bound (q : Nat) (hq : 4 ≤ q) :
    2 * (2 * (q - 1) + 1) ≤ q * q := by sorry
