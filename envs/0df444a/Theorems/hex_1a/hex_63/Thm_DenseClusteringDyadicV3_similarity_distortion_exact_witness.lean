-- Prove2me | Theorems.hex_1a.hex_63.Thm_DenseClusteringDyadicV3_similarity_distortion_exact_witness
-- name    : DenseClusteringDyadicV3.similarity_distortion_exact_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:46:22.954712+00:00
-- url     : https://prove2.me/theorems/1a63ff69-d5ca-538a-bc9f-1ec87b137f14
-- title:
--   Similarity distortion exact witness: Theorem 3.3: Sharp similarity distortion for non-self-adjoint S = A D A⁻¹
-- statement:
--   Theorem 3.3: Sharp similarity distortion for non-self-adjoint S = A D A⁻¹.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DenseClusteringDyadicV3.similarity_distortion_exact_witness` from `src/lean/DenseClusteringDyadicV3.lean` (`ARR-2026-31ED4MTKC18JPSDE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Elementary Dyadic Norm-Boost, Quantitative Finite-Time Spectral Gap Stability, and Sharp Counterexamples for the Dense-Family Transfer-Operator Clustering Crite", AIRR.SCIENCE record ARR-2026-31ED4MTKC18JPSDE, https://airr.science/papers/ARR-2026-31ED4MTKC18JPSDE/ (DOI: 10.5281/zenodo.24652408) — src/lean/DenseClusteringDyadicV3.lean#L374-L388

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem DenseClusteringDyadicV3.similarity_distortion_exact_witness (r g : Int) :
    let A : Mat2 := ⟨1, g, 0, 1⟩
    let Ainv : Mat2 := ⟨1, -g, 0, 1⟩
    let D : Mat2 := ⟨r, 0, 0, -r⟩
    let S := Mat2.mul (Mat2.mul A D) Ainv
    (Mat2.mul A Ainv = Mat2.id) ∧
    (S = ⟨r, -2 * g * r, 0, -r⟩) ∧
    (Mat2.mul S S = Mat2.smul (r * r) Mat2.id) ∧
    (normSq2 (Mat2.apply S 0 1) = r * r * (1 + 4 * g * g)) := by sorry
