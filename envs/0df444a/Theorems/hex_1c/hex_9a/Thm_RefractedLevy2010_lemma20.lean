-- Prove2me | Theorems.hex_1c.hex_9a.Thm_RefractedLevy2010_lemma20
-- name    : RefractedLevy2010.lemma20
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T12:59:14.381151+00:00
-- url     : https://prove2.me/theorems/1c9ae67a-8f38-5dad-bb96-be51723ea8e7
-- title:
--   Lemma 20: convergence of approximating resolvent densities
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. Let $X_n$ be a sequence of bounded-variation spectrally negative Lévy processes on the same probability space (with their own filtrations), each satisfying the drift constraint for $\delta$, converging almost surely uniformly on each compact time interval to $X$; if $X$ has unbounded variation their bounded-variation drifts tend to infinity. For the same initial reserve $x$ and threshold $b$, let $U_n$ be their strong solutions. Let $q>0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $p=\Phi(q)$ and $r=\varphi(q)$ for the greatest nonnegative roots of $\psi(\theta)=q$ and $\psi(\theta)-\delta\theta=q$. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. Define $h(x)=e^{px}+\delta p\int_b^x e^{pz}V(x-z)\,dz$. Define $L_r(f)=\int_b^\infty e^{-rz}f(z)\,dz$. Assume $X$ has unbounded variation. Define $f(y)=e^{-pb}h(x)(r-p)C(y)/p-k(x,y)$, where $C(y)=e^{-r(y-b)}/\delta$ for $y\ge b$ and $C(y)=e^{rb}L_r(z\mapsto W'(z-y))$ for $y<b$. Define $f_n$ by the same formula with the scale functions and greatest nonnegative roots of $X_n$ and its shifted exponent. Then $f_n(y)\to f(y)$ for Lebesgue-almost every $y$. For every real $l\le u$, the full discounted resolvent of $U_n$ on $[l,u]$ converges to $\int_{[l,u]}f(y)\,dy$ as a nonnegative extended integral.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf, pp. 36–37. Density convergence is expressed almost everywhere, as used in the proof; the integral statement is insensitive to versions of densities.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.lemma20
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n))
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p)
    (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (Wn Vn : ℕ → ℝ → ℝ) (pn rn : ℕ → ℝ)
    (hWn : ∀ n, IsScaleFunction (Xn n) q (Wn n))
    (hVn : ∀ n, IsScale (fun θ => (Xn n).ψ θ - δ*θ) q (Vn n))
    (hpn : ∀ n, IsRoot (Xn n).ψ q (pn n))
    (hrn : ∀ n, IsRoot (fun θ => (Xn n).ψ θ - δ*θ) q (rn n)) :
    (∀ᵐ y ∂volume, Tendsto
      (fun n => fullDensity (Wn n) (Vn n) δ b (pn n) (rn n) x y)
      atTop (𝓝 (fullDensity W V δ b p r x y))) ∧
    ∀ l u : ℝ, l ≤ u →
      Tendsto (fun n => occupation P (Un n) q (fun _ => ⊤) (Icc l u))
        atTop (𝓝 (∫⁻ y in Icc l u, ENNReal.ofReal (fullDensity W V δ b p r x y))) := by sorry
