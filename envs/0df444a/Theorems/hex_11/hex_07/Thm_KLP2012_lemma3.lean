-- Prove2me | Theorems.hex_11.hex_07.Thm_KLP2012_lemma3
-- name    : KLP2012.lemma3
-- status  : Open
-- author  : @WillR
-- created : 2026-11-30T18:38:10.173822+00:00
-- url     : https://prove2.me/theorems/1107d715-6fb5-5ff2-b399-ccf74cb94afd
-- title:
--   Lemma 3: unique optimal threshold and its positivity criterion
-- statement:
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$.Let $\delta>0$. If $X$ has bounded-variation paths, assume $\delta<c$, where $c=\gamma+\int_0^1z\nu(dz)$ is its bounded-variation drift. The filtration is completed and right-continuous.Fix discount rate $q>0$.Assume the Lévy measure has a completely monotone density on $(0,\infty)$.Let $W=W^{(q)}$ be the $q$-scale function of $X$, and let $\mathbb W^{(q)}$ be the $q$-scale function of $Y_t=X_t-\delta t$. Put $\Phi(q)=\sup\{\lambda\ge0:\psi(\lambda)=q\}$ and $\varphi(q)=\inf\{\lambda\ge0:\psi(\lambda)-\delta\lambda=q\}$.Set $a^*=\sup\{a\ge0:W^{(q)\prime}(a)\le W^{(q)\prime}(x)\text{ for every }x\ge0\}$, interpreting $W^{(q)\prime}(0)$ as its right derivative. Set $b^*=\sup\{b\ge0:h(b)\le h(x)\text{ for every }x\ge0\}$, the largest global minimiser of $h$. The function $h$ is continuously differentiable and $$h'(b)=\varphi(q)(h(b)-W^{(q)\prime}(b)).$$ It has a unique global minimiser $b^*\in[0,a^*)$. For $b<b^*$, $h(b)<W^{(q)\prime}(b)$; for $b>b^*$, $h(b)>W^{(q)\prime}(b)$. If $b^*>0$, then $h(b^*)=W^{(q)\prime}(b^*)$. Further, $b^*>0$ if and only if at least one of: (i) $\sigma>0$ and $\varphi(q)<2\delta/\sigma^2$; (ii) $\sigma=0$, finite jump activity, and $\varphi(q)<\delta(\nu(0,\infty)+q)/(c(c-\delta))$; or (iii) $\sigma=0$ and infinite jump activity.
-- source:
--   A. E. Kyprianou, R. Loeffen and J.-L. Pérez (2012), Optimal control with absolutely continuous strategies for spectrally negative Lévy processes, Journal of Applied Probability 49(1), 150–166, DOI:10.1239/jap/1331216839. Published paper: https://people.bath.ac.uk/ak257/KLP12.pdf. TeX preprint v1 (13 August 2010): https://arxiv.org/abs/1008.2363. pp. 156–157.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.lemma3
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a) :
    IsGreatest (bMinimizers Wtilde W q δ φ) (bStar Wtilde W q δ φ) ∧
      0 ≤ bStar Wtilde W q δ φ ∧
      bStar Wtilde W q δ φ < a ∧
      (∀ b : ℝ, 0 ≤ b → b < bStar Wtilde W q δ φ →
        hFunction Wtilde W q δ φ (bStar Wtilde W q δ φ) <
          hFunction Wtilde W q δ φ b) ∧
      (∀ b : ℝ, bStar Wtilde W q δ φ < b →
        hFunction Wtilde W q δ φ (bStar Wtilde W q δ φ) <
          hFunction Wtilde W q δ φ b) ∧
      (∀ b > (0 : ℝ),
        deriv (fun y => hFunction Wtilde W q δ φ y) b =
          φ * (hFunction Wtilde W q δ φ b - deriv W b)) ∧
      (bStar Wtilde W q δ φ > 0 ↔
        ((0 < X.σ ∧ φ < 2*δ/X.σ ^ 2) ∨
         (X.σ = 0 ∧ X.ν (Iio (0 : ℝ)) < ⊤ ∧
           φ < δ*((X.ν (Iio (0 : ℝ))).toReal+q) /
             (X.drift*(X.drift-δ))) ∨
         (X.σ = 0 ∧ X.ν (Iio (0 : ℝ)) = ⊤))) := by sorry
