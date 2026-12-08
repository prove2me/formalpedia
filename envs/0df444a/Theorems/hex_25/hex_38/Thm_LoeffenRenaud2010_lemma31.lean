-- Prove2me | Theorems.hex_25.hex_38.Thm_LoeffenRenaud2010_lemma31
-- name    : LoeffenRenaud2010.lemma31
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:06:47.220693+00:00
-- url     : https://prove2.me/theorems/2538e213-9da2-5b31-ac8b-98646f8de4ef
-- title:
--   Lemma 3.1: finiteness of discounted deficits at ruin
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero, with nonmonotone paths, Gaussian coefficient $\sigma$, signed Lévy measure $\nu$ on $(-\infty,0)$ and Laplace exponent $\psi$. Assume its filtration is right-continuous and complete at time zero. Fix $q>0$ and a $q$-scale function $W=W^{(q)}$. Assume $W\in C^1(0,\infty)$. Suppose $\int_{(-\infty,-1]}(-y)\nu(dy)<\infty$ and put $m=\psi'(0+)=\gamma+\int_{(-\infty,-1]}y\,\nu(dy)$, where $\gamma$ is the drift parameter for the cutoff $|y|<1$. For every initial reserve $x\ge0$, the discounted surplus at ruin of the uncontrolled process, set equal to zero if ruin never occurs, is integrable. For every $0\le x\le b$, the corresponding discounted terminal reserve of the barrier strategy at level $b$ is also integrable.
-- source:
--   Loeffen and Renaud (2010), Insurance: Mathematics and Economics 46(1), 98–108, doi:10.1016/j.insmatheco.2009.09.006; accepted manuscript dated 21 September 2009, https://pure.manchester.ac.uk/ws/portalfiles/portal/24537020/POST-PEER-REVIEW-NON-PUBLISHERS.PDF, manuscript pp. 14–15, 20–21.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem LoeffenRenaud2010.lemma31
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν) :
    (∀ x ≥ (0 : ℝ),
      Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1
        (fun _ _ => 0)) P) ∧
    (∀ b x : ℝ, 0 ≤ x → x ≤ b →
      Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1
        (barrierStrategy X x b)) P) := by sorry
