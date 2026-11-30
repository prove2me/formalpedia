-- Prove2me | Theorems.hex_17.hex_0a.Thm_OpenProblems_QEDE007_frozen_vortex_exists
-- name    : OpenProblems.QEDE007.frozen_vortex_exists
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-11-28T22:44:07.522119+00:00
-- url     : https://prove2.me/theorems/170a49fa-4165-569a-80d6-c88fda5ae106
-- title:
--   QED-E007: existence of a frozen vortex equilibrium
-- statement:
--   Let $Q_n$ be the vertex–edge graph of the $n\times n$ subdivided surface of the cube, with Kuramoto dynamics $\dot\theta_i=\sum_{j\sim i}\sin(\theta_j-\theta_i)$. For every odd $n\ge3$ there is a phase configuration $\theta^*$ on the grid with the following four properties.
--
--   1. $\theta^*$ is an equilibrium: $\sum_{j\sim i}\sin(\theta^*_j-\theta^*_i)=0$ at every surface vertex $i$.
--   2. $\theta^*$ is equivariant under the vertical four-fold rotation $\mathrm{rot}(x,y,z)=(n-y,x,z)$ up to a phase shift $\pm\pi/2$: for every surface point $p$, $\theta^*(\mathrm{rot}\,p)=\theta^*(p)\pm\pi/2+2\pi k$ for some integer $k$.
--   3. The winding of $\theta^*$ around each of the central plaquettes of the top and bottom faces is $\pm1$.
--   4. Every edge outside those two central plaquettes has strictly positive Kuramoto weight $\cos(\theta^*_j-\theta^*_i)>0$.
--
--   This is the existence half of QED-E007, strengthened by the positivity of all non-central weights; that positivity is what makes the linear-stability verification reduce to a purely combinatorial connectivity statement.
--
--   **Formalization Note** The predicates `IsEquilibrium`, `IsRotSymmetric`, `windingSum`, `plaquette`, `IsCentralPlaquetteEdge`, and `HasPositiveNoncentralWeights` are the platform definitions for QED-E007 and its frozen-vortex reduction.
-- source:
--   QED-E007, https://floration.github.io/QED/#QED-E007; existence component of the frozen-vortex reduction.

import Mathlib
import Definitions.hex_4d.hex_d1.Def_QED_E007
import Definitions.hex_f7.hex_5d.Def_QED_E007_Vortex

namespace OpenProblems.QEDE007
theorem frozen_vortex_exists (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) :
    ∃ θ : Pt n → ℝ,
      IsEquilibrium θ ∧ IsRotSymmetric θ ∧
      (windingSum θ (plaquette n (Fin.last n)) = 2 * Real.pi ∨
        windingSum θ (plaquette n (Fin.last n)) = -(2 * Real.pi)) ∧
      (windingSum θ (plaquette n 0) = 2 * Real.pi ∨
        windingSum θ (plaquette n 0) = -(2 * Real.pi)) ∧
      HasPositiveNoncentralWeights θ := by sorry
end OpenProblems.QEDE007
