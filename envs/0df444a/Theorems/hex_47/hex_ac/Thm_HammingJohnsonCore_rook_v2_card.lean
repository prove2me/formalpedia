-- Prove2me | Theorems.hex_47.hex_ac.Thm_HammingJohnsonCore_rook_v2_card
-- name    : HammingJohnsonCore.rook_v2_card
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:26:47.893961+00:00
-- url     : https://prove2.me/theorems/47ac7440-935a-5417-b345-8e3f8d1f389b
-- title:
--   Rook v2 card (ARR-2026-5S3E53Z9KX9ZRSVR)
-- statement:
--   Formalized theorem `HammingJohnsonCore.rook_v2_card` from **Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms of q-ary Hamming Graphs H(d,q) and Johnson Graphs J(n,k)** (`ARR-2026-5S3E53Z9KX9ZRSVR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L181-L183

theorem HammingJohnsonCore.rook_v2_card (q : Nat) (hq : 4 ≤ q) :
    2 + (q - 3) + 3 + (q - 3) = 2 * q - 1 := by sorry
