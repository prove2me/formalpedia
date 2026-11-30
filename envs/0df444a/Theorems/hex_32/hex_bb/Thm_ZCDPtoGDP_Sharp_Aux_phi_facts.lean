-- Prove2me | Theorems.hex_32.hex_bb.Thm_ZCDPtoGDP_Sharp_Aux_phi_facts
-- name    : ZCDPtoGDP.Sharp.Aux.phi_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:23:00.495427+00:00
-- url     : https://prove2.me/theorems/32bb544f-5735-592f-89f7-9d9f2aebe8e5
-- title:
--   Standard facts on the normal CDF $\Phi$ and quantile $\Phi^{-1}$
-- statement:
--   Let $\Phi(x)=\int_{-\infty}^x \varphi$ be the standard normal distribution function, with density $\varphi(x)=(2\pi)^{-1/2}e^{-x^2/2}$, and let $\Phi^{-1}(p)=\inf\{x:p\le\Phi(x)\}$ be its quantile function. Then:
--
--   1. $\Phi$ is differentiable everywhere with $\Phi'(x)=\varphi(x)$;
--   2. $\Phi$ is strictly increasing, with $0<\Phi(x)<1$ for all $x$;
--   3. $\Phi(-x)=1-\Phi(x)$;
--   4. $\Phi(x)\to1$ as $x\to\infty$ and $\Phi(x)\to0$ as $x\to-\infty$;
--   5. $\Phi(\Phi^{-1}(p))=p$ for $p\in(0,1)$ and $\Phi^{-1}(\Phi(x))=x$ for all real $x$;
--   6. $\Phi^{-1}(1-p)=-\Phi^{-1}(p)$ for $p\in(0,1)$, and $\Phi^{-1}$ is strictly increasing on $(0,1)$;
--   7. (Chernoff bound) for $x\ge0$,
--   $$1-\Phi(x)\le e^{-x^2/2}.$$
--
--   These are the elementary properties of $\Phi$ and $\Phi^{-1}$ used throughout Appendix B of the paper.
--
--   **Formalization Note** $\Phi$ is `cdf (gaussianReal 0 1)`.
-- source:
--   Chen, Pandey, Awan, Optimal Conversion from Zero-Concentrated to Gaussian Differential Privacy, STOC 2027 submission #235, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/235.pdf, App. B, p. 13 (identities used for eq. (6)) and p. 18 (Chernoff bound in the proof of Lemma 17)

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZCDPtoGDP.Sharp.Aux
open ZCDPtoGDP.Sharp

theorem phi_facts :
    (∀ x : ℝ, HasDerivAt stdNormalCDF
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) x) ∧
    StrictMono stdNormalCDF ∧
    (∀ x : ℝ, 0 < stdNormalCDF x ∧ stdNormalCDF x < 1) ∧
    (∀ x : ℝ, stdNormalCDF (-x) = 1 - stdNormalCDF x) ∧
    Tendsto stdNormalCDF atTop (𝓝 1) ∧ Tendsto stdNormalCDF atBot (𝓝 0) ∧
    (∀ p : ℝ, 0 < p → p < 1 → stdNormalCDF (stdNormalQuantile p) = p) ∧
    (∀ x : ℝ, stdNormalQuantile (stdNormalCDF x) = x) ∧
    (∀ p : ℝ, 0 < p → p < 1 → stdNormalQuantile (1 - p) = - stdNormalQuantile p) ∧
    StrictMonoOn stdNormalQuantile (Set.Ioo 0 1) ∧
    (∀ x : ℝ, 0 ≤ x → 1 - stdNormalCDF x ≤ Real.exp (-x ^ 2 / 2)) := by sorry

end ZCDPtoGDP.Sharp.Aux
