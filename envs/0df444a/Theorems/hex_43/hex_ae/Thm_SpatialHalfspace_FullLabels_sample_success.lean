-- Prove2me | Theorems.hex_43.hex_ae.Thm_SpatialHalfspace_FullLabels_sample_success
-- name    : SpatialHalfspace.FullLabels.sample_success
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:49.021948+00:00
-- url     : https://prove2.me/theorems/43ae0074-4812-5e40-a0fe-c25dcf0cd874
-- title:
--   Simultaneous local estimation over $\mathcal E(\mu_D)$
-- statement:
--   This is the simultaneous estimation guarantee used in the proof of Theorem 5.1 (Lemma B.3 of the source with the known feature masses of $\mu_D$).
--
--   Let $D\ge2$, $q=\lfloor D/2\rfloor$, $0<\varepsilon<1/4$, $0<\delta<1$, and let $N$ be an integer with
--   $$N\ge\frac{512\ln(6D/\delta)}{\varepsilon^2}.$$
--   Let $P\in\mathcal E(\mu_D)$ and let every terminal $u=(e,b)$ observe i.i.d. examples $(X_{u,i},Y_{u,i})_{i\ge0}$ from $P_u$, independently across terminals. For the support points $x_0=a_e$, $x_1=z_{e,0}$, $x_2=z_{e,1}$ with masses $m_0=\alpha$, $m_1=m_2=\rho$, define
--   $$\hat\eta_{u,j}=\frac1{m_j}\cdot\frac{\#\{i<N:(X_{u,i},Y_{u,i})=(x_j,1)\}}{N}.$$
--   Then with probability at least $1-\delta$, simultaneously for all terminals $u$ and all $j\in\{0,1,2\}$,
--   $$\bigl|\hat\eta_{u,j}-P_u(Y=1\mid X=x_j)\bigr|\le 2\varepsilon .$$
-- source:
--   V. Yang, Spatial Communication Complexity of Agnostic Halfspace Learning, STOC 2027 submission #119, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/119.pdf, p. 16, Lemma B.3, and p. 17 (proof of Theorem 5.1)

import Definitions.hex_ed.hex_02.Def_SpatialHalfspace_FullLabels_Construction

open MeasureTheory ProbabilityTheory UnderstandingML
open scoped ENNReal

namespace SpatialHalfspace.FullLabels

open Classical in
/-- Simultaneous local estimation over `E(μ_D)` (Lemma B.3 with known masses). Let `D ≥ 2`,
`0 < ε < 1/4`, `0 < δ < 1` and `N ≥ 512 ln(6D/δ)/ε²`. For every `P ∈ E(μ_D)`, with probability at
least `1 − δ` over the sample model, every terminal `u = (e, b)` and every nonzero support point
`x_j ∈ {a_e, z_{e,0}, z_{e,1}}` (masses `α, ρ, ρ`) satisfy
`|(#{i < N : (X_{u,i}, Y_{u,i}) = (x_j, 1)}/N)/μ_u(x_j) − η_{u,x_j}| ≤ 2ε`. -/
theorem sample_success (D : ℕ) (hD : 2 ≤ D) (ε δ : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (N : ℕ) (hN : 512 * Real.log (6 * D / δ) / ε ^ 2 ≤ N)
    (Pt : Term D → Measure (Example D)) (hPt : Pt ∈ env (muD D)) :
    ENNReal.ofReal (1 - δ) ≤ sampleModel Pt {x | ∀ u : Term D, ∀ j : Fin 3,
      |(((Finset.range N).filter fun i => x u i = (pairPoint u.1 j, true)).card : ℝ) / N /
          (![alpha, rho, rho] j) - condProbOne (Pt u) (pairPoint u.1 j)| ≤ 2 * ε} := by sorry

end SpatialHalfspace.FullLabels
