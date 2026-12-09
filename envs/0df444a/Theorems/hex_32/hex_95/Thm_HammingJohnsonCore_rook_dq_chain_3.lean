-- Prove2me | Theorems.hex_32.hex_95.Thm_HammingJohnsonCore_rook_dq_chain_3
-- name    : HammingJohnsonCore.rook_dq_chain_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:27:05.357471+00:00
-- url     : https://prove2.me/theorems/32950460-935e-5da4-bda0-fc01ae3579bd
-- title:
--   Rook dq chain 3 (ARR-2026-5S3E53Z9KX9ZRSVR)
-- statement:
--   Formalized theorem `HammingJohnsonCore.rook_dq_chain_3` from **Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms of q-ary Hamming Graphs H(d,q) and Johnson Graphs J(n,k)** (`ARR-2026-5S3E53Z9KX9ZRSVR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L194-L196

theorem HammingJohnsonCore.rook_dq_chain_3 (q t : Nat) :
    (q * ((2 * q - 3) * t)) ∣ (2 * q * (q * ((2 * q - 3) * t))) := by sorry
