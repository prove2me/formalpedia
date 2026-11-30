-- Prove2me | Theorems.hex_0e.hex_61.Thm_ParallelDiffusionLB_NearIsotropic_infra_score_centerLaw
-- name    : ParallelDiffusionLB.NearIsotropic.infra_score_centerLaw
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:35:58.889489+00:00
-- url     : https://prove2.me/theorems/0e6182d9-1b4b-4565-bf18-c60b9553cc20
-- title:
--   The score of the product target is the concatenation of block scores
-- statement:
--   Let $S=(S_1,\dots,S_B)$ be books with every codebook nonempty, and $\tau>0$. For every $x\in\mathbb R^d$,
--   $$s^S_\tau(x)=\mathrm{join}\Big(\big(s^{S_j}_\tau(x_j)\big)_{j\le B},\ s^0_{\tau,\rm pad}(x_{\rm pad})\Big),$$
--   where $s^S_\tau=\nabla\log(\mu_S*\varphi_\tau)$ is the score of the product center law, $s^{S_j}_\tau$ the score of block $j$'s smoothed codebook, and $s^0_{\tau,\rm pad}$ the score of the smoothed uniform-sign padding.
--
--   **Formalization Note.** Measures on Euclidean spaces carry their Borel $\sigma$-algebras; `uniformFinset C` is the equal-weight law on a finite set, `smoothLaw μ τ` is the law of $Y+\tau Z$ and `smoothDensity μ τ` its explicit Gaussian-convolution density.
-- source:
--   Wang–Kou, Lower Bounds for Parallel Diffusion Sampling, STOC 2027 submission #660, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/660.pdf, §2.3, p. 6 ("the score of a smoothed product distribution is the concatenation of the scores of its smoothed factors")

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace ParallelDiffusionLB.NearIsotropic
theorem infra_score_centerLaw (L : Layout) (S : L.Books) (hS : L.booksValid S) (τ : ℝ) (hτ : 0 < τ)
    (x : E L.d) :
    score (L.centerLaw S) τ x =
      L.join (fun j => blockScore (S j) τ (L.block x j)) (nullScore L.pad τ (L.padding x)) := by sorry
end ParallelDiffusionLB.NearIsotropic
