-- Prove2me | Theorems.hex_00.hex_b2.Thm_LoeffenRenaud2010_appendix_deficit
-- name    : LoeffenRenaud2010.appendix_deficit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:10:29.902689+00:00
-- url     : https://prove2.me/theorems/00b2f524-1299-5d0a-b7ca-09cc27f1134e
-- title:
--   Appendix: discounted uncontrolled deficit identity and vanishing limit
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero, with nonmonotone paths, Gaussian coefficient $\sigma$, signed Lévy measure $\nu$ on $(-\infty,0)$ and Laplace exponent $\psi$. Assume its filtration is right-continuous and complete at time zero. Fix $q>0$ and a $q$-scale function $W=W^{(q)}$. Assume $W\in C^1(0,\infty)$. Suppose $\int_{(-\infty,-1]}(-y)\nu(dy)<\infty$ and put $m=\psi'(0+)=\gamma+\int_{(-\infty,-1]}y\,\nu(dy)$, where $\gamma$ is the drift parameter for the cutoff $|y|<1$. Let $\phi=\Phi(q)>0$ be the largest nonnegative solution of $\psi(\phi)=q$, and let $d_q(x)$ be the expected discounted surplus at uncontrolled ruin, with zero contribution at infinite ruin. For every $x\ge0$, $$d_q(x)=x-m\int_0^x W(z)\,dz+q\int_0^x\int_0^z W(y)\,dy\,dz-\frac{q-\phi m}{\phi^2}W(x).$$ Moreover $d_q(x)\to0$ as $x\to\infty$.
-- source:
--   Loeffen and Renaud (2010), Insurance: Mathematics and Economics 46(1), 98–108, doi:10.1016/j.insmatheco.2009.09.006; accepted manuscript dated 21 September 2009, https://pure.manchester.ac.uk/ws/portalfiles/portal/24537020/POST-PEER-REVIEW-NON-PUBLISHERS.PDF, manuscript pp. 21–23. Equations (31) and (36), supporting Lemma 4.1.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem LoeffenRenaud2010.appendix_deficit
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (φ : ℝ) (hφ : 0 < φ)
    (hroot : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ) :
    (∀ x ≥ (0 : ℝ),
      (∫ ω, LoeffenRenaud2010.discountedTerminal X q x 0 1
        (fun _ _ => 0) ω ∂P) =
      x - (LoeffenRenaud2010.meanRate X) * LoeffenRenaud2010.integratedScale W x +
        q * (∫ z in (0 : ℝ)..x, LoeffenRenaud2010.integratedScale W z) -
        (q-φ*(LoeffenRenaud2010.meanRate X))/φ^2 * W x) ∧
    Tendsto (fun x : ℝ => ∫ ω,
      LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0) ω ∂P)
        atTop (𝓝 0) := by sorry
