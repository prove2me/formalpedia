-- Prove2me | Theorems.hex_24.hex_11.Thm_ParallelDiffusionLB_NearIsotropic_infra_klDiv_blockLaw
-- name    : ParallelDiffusionLB.NearIsotropic.infra_klDiv_blockLaw
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:36:28.361614+00:00
-- url     : https://prove2.me/theorems/24110d2a-c535-4b3b-90d8-b2b3a3951326
-- title:
--   Relative entropy of a smoothed codebook to the smoothed cube
-- statement:
--   Let $S\subseteq\{-1,+1\}^m$ be a nonempty codebook and $\tau>0$. By (18), $p^S_\tau/q_\tau=|S|^{-1}\sum_{y\in S}L_\tau(y,\cdot)$. The function $x\mapsto\log\big(|S|^{-1}\sum_{y\in S}L_\tau(y,x)\big)$ is integrable under $p^S_\tau$ and
--   $$D_{\rm KL}\big(p^S_\tau\,\|\,q_\tau\big)=E_{X\sim p^S_\tau}\log\Big(\frac1{|S|}\sum_{y\in S}L_\tau(y,X)\Big)$$
--   (a finite value).
--
--   **Formalization Note.** Measures on Euclidean spaces carry their Borel $\sigma$-algebras; `uniformFinset C` is the equal-weight law on a finite set, `smoothLaw μ τ` is the law of $Y+\tau Z$ and `smoothDensity μ τ` its explicit Gaussian-convolution density.
-- source:
--   Wang–Kou, Lower Bounds for Parallel Diffusion Sampling, STOC 2027 submission #660, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/660.pdf, Appendix A.2, eq. (18) p. 20 and Lemma A.6 proof, p. 22

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace ParallelDiffusionLB.NearIsotropic
theorem infra_klDiv_blockLaw {m : ℕ} (S : Finset (Cube m)) (hS : S.Nonempty) (τ : ℝ) (hτ : 0 < τ) :
    Integrable (fun x => Real.log ((S.card : ℝ)⁻¹ * ∑ y ∈ S, likelihood τ y x)) (blockLaw S τ) ∧
    InformationTheory.klDiv (blockLaw S τ) (nullLaw m τ) =
      ENNReal.ofReal (∫ x, Real.log ((S.card : ℝ)⁻¹ * ∑ y ∈ S, likelihood τ y x) ∂(blockLaw S τ)) := by sorry
end ParallelDiffusionLB.NearIsotropic
