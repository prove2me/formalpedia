-- Prove2me | Theorems.hex_0a.hex_c6.Thm_HammingJohnsonCore_hamming_chain_1
-- name    : HammingJohnsonCore.hamming_chain_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:25:25.03866+00:00
-- url     : https://prove2.me/theorems/0ac60b96-7881-55c6-9005-bed14faa80cc
-- title:
--   Hamming chain 1: 4. q-ary Hamming divisibility chain:
-- statement:
--   4. q-ary Hamming divisibility chain:
--       q | d*q*(q-1) | t = d*(q-1)*q^(d-1) | t * q^(d-2) * (d*(q-1)+1) | t * q^(d-1) * (d*(q-1)+1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HammingJohnsonCore.hamming_chain_1` from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L44-L49

theorem HammingJohnsonCore.hamming_chain_1 (d q : Nat) :
    q ∣ (d * q * (q - 1)) := by sorry
