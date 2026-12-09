-- Prove2me | Theorems.hex_3a.hex_6c.Thm_DistanceLaplacianSNFCore_paley_odd_3q_minus_6
-- name    : DistanceLaplacianSNFCore.paley_odd_3q_minus_6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:49:52.5062+00:00
-- url     : https://prove2.me/theorems/3a6cdcc8-962b-505a-96b4-91aa453d2ac2
-- title:
--   Paley odd 3q minus 6: Exact oddness of 3*q - 6 for q = 4*t + 1 (t >= 1)
-- statement:
--   Exact oddness of 3*q - 6 for q = 4*t + 1 (t >= 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianSNFCore.paley_odd_3q_minus_6` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-5AHVZ4F0J29WDREP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Distance Laplacians and Distance Signless Laplacians: Twin-Module Compression, Diameter-2 Join Congruence, Multipartite", AIRR.SCIENCE record ARR-2026-5AHVZ4F0J29WDREP, https://airr.science/papers/ARR-2026-5AHVZ4F0J29WDREP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L210-L213

theorem DistanceLaplacianSNFCore.paley_odd_3q_minus_6 (t : Nat) (ht : 1 <= t) :
    (3 * (4 * t + 1) - 6) % 2 = 1 := by sorry
