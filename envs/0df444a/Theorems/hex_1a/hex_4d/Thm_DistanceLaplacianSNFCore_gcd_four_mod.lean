-- Prove2me | Theorems.hex_1a.hex_4d.Thm_DistanceLaplacianSNFCore_gcd_four_mod
-- name    : DistanceLaplacianSNFCore.gcd_four_mod
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:49:23.251398+00:00
-- url     : https://prove2.me/theorems/1a4dff57-8433-56f4-a600-05152e739ac5
-- title:
--   Gcd four mod: Helper: gcd(4, x) = gcd(4, x % 4)
-- statement:
--   Helper: gcd(4, x) = gcd(4, x % 4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianSNFCore.gcd_four_mod` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-5AHVZ4F0J29WDREP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Distance Laplacians and Distance Signless Laplacians: Twin-Module Compression, Diameter-2 Join Congruence, Multipartite", AIRR.SCIENCE record ARR-2026-5AHVZ4F0J29WDREP, https://airr.science/papers/ARR-2026-5AHVZ4F0J29WDREP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L112-L114

theorem DistanceLaplacianSNFCore.gcd_four_mod (x : Nat) : Nat.gcd 4 x = Nat.gcd 4 (x % 4) := by sorry
