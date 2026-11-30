-- Prove2me | Theorems.hex_42.hex_69.Thm_FiniteEnergyPlane_exists_contDiffOn_leftInverse_on_image_ball
-- name    : FiniteEnergyPlane.exists_contDiffOn_leftInverse_on_image_ball
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T10:52:23.726259+00:00
-- url     : https://prove2.me/theorems/4269c07c-718b-43e3-b4d0-92d5835e0bc1
-- title:
--   Smooth left inverse on the image of a small ball (inverse function theorem)
-- statement:
--   Let $E$, $F$ be real Banach spaces, $U \subseteq E$ open, $\Phi : E \to F$ of class $C^\infty$ on $U$, $q_0 \in U$, and suppose $\Phi$ has derivative $L$ at $q_0$ for a continuous linear isomorphism $L : E \to F$. Then for every $\varepsilon > 0$ there are $0 < \delta \le \varepsilon$ and $\Psi : F \to E$ such that the image $\Phi(B(q_0, \delta))$ is open, $\Psi$ is $C^\infty$ on it, and for every $q \in B(q_0, \delta)$: $\Psi(\Phi(q)) = q$ and $D\Psi(\Phi(q)) \circ D\Phi(q) = \mathrm{id}_E$.
--
--   **Role.** A ready-to-use form of the smooth inverse function theorem: a smooth local inverse defined on an explicit open set (the image of a ball of prescribed small radius), with the derivative identity included. It is the standard tool for building smooth local coordinates from a parametrization.
-- source:
--   Standard calculus/topology lemma; used in the setting of H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), Theorem 4.4

import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A smooth map between Banach spaces whose derivative at `q₀` is invertible has, on the image of
some small ball around `q₀` (of radius at most a prescribed `ε`), a smooth inverse: the image is
open, the inverse is `C^∞` on it, inverts the map on the ball, and its derivative at `Φ q` is a left
inverse of `DΦ(q)`. -/
theorem exists_contDiffOn_leftInverse_on_image_ball {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Φ : E → F) (U : Set E) (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) (q₀ : E) (hq₀ : q₀ ∈ U)
    (L : E ≃L[ℝ] F) (hL : HasFDerivAt Φ (L : E →L[ℝ] F) q₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∃ Ψ : F → E, IsOpen (Φ '' ball q₀ δ) ∧ ContDiffOn ℝ ∞ Ψ (Φ '' ball q₀ δ) ∧
      ∀ q ∈ ball q₀ δ, Ψ (Φ q) = q ∧
        (fderiv ℝ Ψ (Φ q)).comp (fderiv ℝ Φ q) = ContinuousLinearMap.id ℝ E := by
  sorry

end FiniteEnergyPlane
