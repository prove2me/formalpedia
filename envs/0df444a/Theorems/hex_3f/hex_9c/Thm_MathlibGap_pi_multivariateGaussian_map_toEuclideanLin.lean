-- Prove2me | Theorems.hex_3f.hex_9c.Thm_MathlibGap_pi_multivariateGaussian_map_toEuclideanLin
-- name    : MathlibGap.pi_multivariateGaussian_map_toEuclideanLin
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-28T16:43:45.426795+00:00
-- url     : https://prove2.me/theorems/3f9cb062-c4f8-5f55-9b81-5e1e2810e847
-- title:
--   Linear images of i.i.d. Gaussian rows are i.i.d. Gaussian
-- statement:
--   Let $S$ be a positive semidefinite $m \times m$ matrix and let $C$ be a $k \times m$ matrix. Let $Z_1, \dots, Z_n$ be independent random vectors in $\mathbb{R}^m$, each with law $N_m(0, S)$. Then $CZ_1, \dots, CZ_n$ are independent, and each has law $N_k(0, CSC^{\mathsf T})$. In product form, the image of the product law under the row-wise map $\Phi_C(z_1, \dots, z_n) = (Cz_1, \dots, Cz_n)$ is again a product law:
--
--   $$
--   \Big(\bigotimes_{i=1}^{n} N_m(0, S)\Big) \circ \Phi_C^{-1} = \bigotimes_{i=1}^{n} N_k\big(0,\, CSC^{\mathsf T}\big).
--   $$
--
--   **Formalization note.** The law $N_m(0, S)$ is Mathlib's `multivariateGaussian 0 S` on `EuclideanSpace ℝ (Fin m)`, and $z \mapsto Cz$ is `Matrix.toEuclideanLin C`. The one-row case is `MathlibGap.multivariateGaussian_map_toEuclideanLin`.

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace MathlibGap

theorem pi_multivariateGaussian_map_toEuclideanLin {m n k : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.PosSemidef) (C : Matrix (Fin k) (Fin m) ℝ) :
    Measure.pi (fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (C * S * Cᵀ)) =
      (Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) S).map
        (fun Z i => Matrix.toEuclideanLin C (Z i)) := by sorry

end MathlibGap
