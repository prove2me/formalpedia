-- Prove2me | Theorems.hex_03.hex_79.Thm_PolyakJuditsky_Averaging_tendstoInDistribution_multivariateGaussian_of_inner
-- name    : PolyakJuditsky.Averaging.tendstoInDistribution_multivariateGaussian_of_inner
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:10:51.139757+00:00
-- url     : https://prove2.me/theorems/03796c50-20dc-5a1c-84d9-a9f64aa5ea39
-- title:
--   Cramér–Wold device for a multivariate Gaussian limit
-- statement:
--   Let $Y_n$ be random vectors in $\mathbb R^N$ and $\Sigma$ a positive semidefinite matrix. If for every $u\in\mathbb R^N$ the scalar projections satisfy
--
--   $$\langle u,Y_n\rangle\xrightarrow{D}N(0,u^T\Sigma u),$$
--
--   then $Y_n\xrightarrow{D}N(0,\Sigma)$.
--
--   This is the Cramér–Wold reduction of a multivariate central limit theorem to scalar ones, used to derive the vector martingale CLT behind Theorem 1 of Polyak–Juditsky from a scalar martingale CLT.
-- source:
--   H. Cramér, H. Wold, Some theorems on distribution functions, J. London Math. Soc. 11 (1936) 290-294; used in B. T. Polyak, A. B. Juditsky, Acceleration of stochastic approximation by averaging, SIAM J. Control Optim. 30(4) (1992) 838-855, https://doi.org/10.1137/0330046, proof of Theorem 1, p. 847

import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology
namespace PolyakJuditsky.Averaging

theorem tendstoInDistribution_multivariateGaussian_of_inner {N : ℕ} {Ω : Type*}
    {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (Cov : Matrix (Fin N) (Fin N) ℝ)
    (hCov : Cov.PosSemidef) (hY : ∀ n, AEMeasurable (Y n) P)
    (h : ∀ u : EuclideanSpace ℝ (Fin N), TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) => inner ℝ u (Y n ω)) atTop id (fun _ => P)
      (gaussianReal 0 (∑ i, ∑ j, u i * Cov i j * u j).toNNReal)) :
    TendstoInDistribution Y atTop id (fun _ => P) (multivariateGaussian 0 Cov) := by sorry

end PolyakJuditsky.Averaging
