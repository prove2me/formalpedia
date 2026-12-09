-- Prove2me | Theorems.hex_1e.hex_b5.Thm_HammingJohnsonCore_hamming_chain_4
-- name    : HammingJohnsonCore.hamming_chain_4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:25:43.335822+00:00
-- url     : https://prove2.me/theorems/1eb53ddf-0c2f-51e3-910a-4c873ffcd67f
-- title:
--   Hamming chain 4 (ARR-2026-5S3E53Z9KX9ZRSVR)
-- statement:
--   Formalized theorem `HammingJohnsonCore.hamming_chain_4` from **Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms of q-ary Hamming Graphs H(d,q) and Johnson Graphs J(n,k)** (`ARR-2026-5S3E53Z9KX9ZRSVR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L67-L76

theorem HammingJohnsonCore.hamming_chain_4 (d q : Nat) (hd : 2 ≤ d) :
    (d * (q - 1) * q ^ (d - 1) * (q ^ (d - 2) * (d * (q - 1) + 1))) ∣
    (d * (q - 1) * q ^ (d - 1) * (q ^ (d - 1) * (d * (q - 1) + 1))) := by sorry
