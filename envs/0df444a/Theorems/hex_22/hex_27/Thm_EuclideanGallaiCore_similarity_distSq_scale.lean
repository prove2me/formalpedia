-- Prove2me | Theorems.hex_22.hex_27.Thm_EuclideanGallaiCore_similarity_distSq_scale
-- name    : EuclideanGallaiCore.similarity_distSq_scale
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:27:25.446751+00:00
-- url     : https://prove2.me/theorems/22275277-0599-53eb-9c94-45021dcf22f9
-- title:
--   Similarity dist Sq scale: Theorem 1 (Universal Arbitrary-Dimension Homothety / Similarity Squared-Distance Law):
-- statement:
--   Theorem 1 (Universal Arbitrary-Dimension Homothety / Similarity Squared-Distance Law):
--       For EVERY dimension d in Nat, scaling factor lam : Int, translation t : Fin d -> Int,
--       and points x, y : Fin d -> Int, the similarity map T(z) = lam * z + t satisfies:
--         distSq (T x) (T y) = (lam * lam) * distSq x y!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EuclideanGallaiCore.similarity_distSq_scale` from `lean/EuclideanGallaiCore.lean` (`ARR-2026-2A7A1Z3VY68K0SN8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Similarity, Subspace-Equivalence, and Rainbow Union-Bound Certificates for the Canonical Euclidean Gallai Theorem", AIRR.SCIENCE record ARR-2026-2A7A1Z3VY68K0SN8, https://airr.science/papers/ARR-2026-2A7A1Z3VY68K0SN8/ (DOI: 10.5281/zenodo.24646471) â€” lean/EuclideanGallaiCore.lean#L25-L42

import Definitions.hex_1d.hex_32.Def_EuclideanGallaiCore_8K0SN8

open EuclideanGallaiCore

theorem EuclideanGallaiCore.similarity_distSq_scale {d : Nat} (lam : Int) (t x y : Fin d → Int) :
    distSq (fun i => lam * x i + t i) (fun i => lam * y i + t i) =
      (lam * lam) * distSq x y := by sorry
