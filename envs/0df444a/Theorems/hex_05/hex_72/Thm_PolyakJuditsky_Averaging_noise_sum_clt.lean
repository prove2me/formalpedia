-- Prove2me | Theorems.hex_05.hex_72.Thm_PolyakJuditsky_Averaging_noise_sum_clt
-- name    : PolyakJuditsky.Averaging.noise_sum_clt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:17.285932+00:00
-- url     : https://prove2.me/theorems/0572f36c-cac3-5bc9-9a3b-6d044eb7d0a5
-- title:
--   Vector martingale CLT: $\frac1{\sqrt t}\sum_{j<t}B\xi_j\Rightarrow N(0,BSB^T)$
-- statement:
--   Let $(\xi_t)_{t\ge1}$ be an $\mathbb R^N$-valued noise satisfying Assumptions 2.3, 2.4 and 2.5(a): an adapted square-integrable martingale difference with $\sup_tE(|\xi_t|^2\mid\mathcal F_{t-1})<\infty$ a.s., the conditional Lindeberg condition, and $E(\xi_t\xi_t^T\mid\mathcal F_{t-1})\to S$ in probability. Then for every matrix $B$,
--
--   $$\frac1{\sqrt t}\sum_{j=1}^{t-1}B\,\xi_j\xrightarrow{D}N(0,BSB^T).$$
--
--   This is the martingale central limit theorem invoked for the second term of (A9) in the proof of Theorem 1 (p. 847), with $B=A^{-1}$.
-- source:
--   B. T. Polyak, A. B. Juditsky, Acceleration of stochastic approximation by averaging, SIAM J. Control Optim. 30(4) (1992) 838-855, https://doi.org/10.1137/0330046, proof of Theorem 1, p. 847

import Mathlib
import Definitions.hex_33.hex_28.Def_PolyakJuditsky_Averaging_Model
import Definitions.hex_c5.hex_70.Def_PolyakJuditsky_Averaging_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
namespace PolyakJuditsky.Averaging

theorem noise_sum_clt {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (S : Matrix (Fin N) (Fin N) ℝ)
    (hξ : LinearNoiseAssumptions P ℱ ξ S) (B : Matrix (Fin N) (Fin N) ℝ) :
    TendstoInDistribution
      (fun (t : ℕ) (ω : Ω) => (Real.sqrt t)⁻¹ • ∑ j ∈ Finset.Ico 1 t, matApply B (ξ j ω))
      atTop id (fun _ => P) (multivariateGaussian 0 (B * S * B.transpose)) := by sorry

end PolyakJuditsky.Averaging
