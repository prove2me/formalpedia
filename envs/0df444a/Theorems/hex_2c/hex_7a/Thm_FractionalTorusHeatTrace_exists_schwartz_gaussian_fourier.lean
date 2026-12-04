-- Prove2me | Theorems.hex_2c.hex_7a.Thm_FractionalTorusHeatTrace_exists_schwartz_gaussian_fourier
-- name    : FractionalTorusHeatTrace.exists_schwartz_gaussian_fourier
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-01T09:59:14.594089+00:00
-- url     : https://prove2.me/theorems/2c7a2a46-72e5-5789-866e-42650ea82136
-- title:
--   Schwartz Gaussian Witness and Explicit Fourier Transform on Euclidean Space
-- statement:
--   Let $d \in \mathbb{N}$ and let $a > 0$ be a real parameter. Prove that there exists a complex-valued Schwartz function $G \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$ such that for all $x, \xi \in \mathbb{R}^d$,
--   $$G(x) = \exp\!\left(-a \|x\|^2\right) \qquad \text{and} \qquad (\mathcal{F} G)(\xi) = \left(\frac{\pi}{a}\right)^{d/2} \exp\!\left(-\frac{\pi^2}{a} \|\xi\|^2\right),$$
--   where $\mathcal{F} G$ is Mathlib's normalized Fourier transform `𝓕 G`.
-- source:
--   Decomposition lemma 2C for Milestone 2 (classical theta Poisson identity) of FractionalTorusHeatTrace.

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

open scoped FourierTransform SchwartzMap

namespace FractionalTorusHeatTrace

theorem exists_schwartz_gaussian_fourier
    (d : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ G : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      (∀ x : EuclideanSpace ℝ (Fin d),
        G x = ((Real.exp (-a * ‖x‖ ^ 2) : ℝ) : ℂ)) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin d),
        𝓕 G ξ =
          (((Real.pi / a) ^ ((d : ℝ) / 2) *
            Real.exp (-(Real.pi ^ 2 / a) * ‖ξ‖ ^ 2) : ℝ) : ℂ)) := by sorry

end FractionalTorusHeatTrace
