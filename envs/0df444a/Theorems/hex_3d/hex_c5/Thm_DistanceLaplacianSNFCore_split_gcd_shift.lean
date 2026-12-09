-- Prove2me | Theorems.hex_3d.hex_c5.Thm_DistanceLaplacianSNFCore_split_gcd_shift
-- name    : DistanceLaplacianSNFCore.split_gcd_shift
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:48:35.657389+00:00
-- url     : https://prove2.me/theorems/3dc5527d-cf5e-5f8a-bf23-fb8b3f935947
-- title:
--   Split gcd shift: Shift invariance of gcd for complete split parameters: gcd(a + b, a + 2*b) = gcd(a, b)
-- statement:
--   Shift invariance of gcd for complete split parameters: gcd(a + b, a + 2*b) = gcd(a, b).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianSNFCore.split_gcd_shift` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-5AHVZ4F0J29WDREP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Distance Laplacians and Distance Signless Laplacians: Twin-Module Compression, Diameter-2 Join Congruence, Multipartite", AIRR.SCIENCE record ARR-2026-5AHVZ4F0J29WDREP, https://airr.science/papers/ARR-2026-5AHVZ4F0J29WDREP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L52-L55

theorem DistanceLaplacianSNFCore.split_gcd_shift (a b : Nat) : Nat.gcd (a + b) (a + 2 * b) = Nat.gcd a b := by sorry
