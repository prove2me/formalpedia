-- Prove2me | Theorems.hex_2b.hex_bb.Thm_HammingJohnsonCore_johnson_g_dvd_quot
-- name    : HammingJohnsonCore.johnson_g_dvd_quot
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:27:22.960941+00:00
-- url     : https://prove2.me/theorems/2bbb13a9-ea22-526b-b813-5605dd778f15
-- title:
--   Johnson g dvd quot (ARR-2026-5S3E53Z9KX9ZRSVR)
-- statement:
--   Formalized theorem `HammingJohnsonCore.johnson_g_dvd_quot` from **Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms of q-ary Hamming Graphs H(d,q) and Johnson Graphs J(n,k)** (`ARR-2026-5S3E53Z9KX9ZRSVR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L147-L156

theorem HammingJohnsonCore.johnson_g_dvd_quot (n k : Nat) (hk : k ≤ n) :
    Nat.gcd n k ∣ (k * (n - k)) / Nat.gcd n k := by sorry
