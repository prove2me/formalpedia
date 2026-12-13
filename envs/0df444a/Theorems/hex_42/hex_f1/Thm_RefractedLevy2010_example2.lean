-- Prove2me | Theorems.hex_42.hex_f1.Thm_RefractedLevy2010_example2
-- name    : RefractedLevy2010.example2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T13:06:17.968959+00:00
-- url     : https://prove2.me/theorems/42f13e69-bcf1-593d-9287-f235dfe23382
-- title:
--   Example 2: hyper-exponential scale functions and threshold dividends
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $q>0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $p=\Phi(q)$ and $r=\varphi(q)$ for the greatest nonnegative roots of $\psi(\theta)=q$ and $\psi(\theta)-\delta\theta=q$. Suppose $X$ is of bounded variation with premium rate $c>\delta$ and its negative claim magnitudes have Lévy density $\lambda\sum_{i=1}^{N}A_i\alpha_i e^{-\alpha_i y}$ for $y>0$, where $N\ge1$, $\lambda>0$, $A_i,\alpha_i>0$, $\sum_iA_i=1$, the rates are distinct and $c>\lambda\sum_i A_i/\alpha_i$. Take $x,b\ge0$. Its Laplace exponent for nonnegative arguments equals the rational function $\psi_*(t)=ct-\lambda+\lambda\sum_i A_i\alpha_i/(\alpha_i+t)$. There exist two lists of distinct real roots $\theta_0,\ldots,\theta_N$ and $\rho_0,\ldots,\rho_N$, disjoint from one another and from the poles $-\alpha_i$, exhausting the solutions of $\psi_*(t)=q$ and $\psi_*(t)-\delta t=q$ respectively away from the poles. The first roots are $p$ and $r$; all others are negative. All roots are simple. Let $D_i=1/\psi_*'(\theta_i)$, $E_j=1/(\psi_*'(\rho_j)-\delta)$ and $F=r\sum_iD_i\theta_i e^{\theta_i b}/(r-\theta_i)$. Then $F>0$ and, for $t\ge0$, $W(t)=\sum_iD_i e^{\theta_i t}$ and $V(t)=\sum_j E_j e^{\rho_j t}$. Also $\sum_i E_0D_i\theta_i e^{\theta_i b}/(\rho_0-\theta_i)/F-E_0/\rho_0=0$. The expected discounted threshold dividends until ruin equal
--
--   $$
--   D(x)=\begin{cases}\displaystyle\frac{\sum_i D_i e^{\theta_i x}}F,&x\le b,\\ \displaystyle\frac\delta q+\delta\sum_j\left(\frac{\sum_i E_jD_i\theta_i e^{\theta_i b}/(\rho_j-\theta_i)}F-\frac{E_j}{\rho_j}\right)e^{\rho_j(x-b)},&x>b.\end{cases}
--   $$
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf, pp. 41–42. The exponential-mixture density includes alpha_i (omitted in the printed density); the shifted residue denominator is psi'−delta, not psi'. Repeated rates are grouped before partial fractions, so the remaining rates are distinct. The Laplace exponent is asserted on the nonnegative domain used by the model.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.example2
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p)
    (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (n : ℕ) (c l : ℝ) (A α : Fin (n+1) → ℝ)
    (hl : 0 < l) (hc : δ < c)
    (hA : ∀ i, 0 < A i) (hα : ∀ i, 0 < α i)
    (hsum : ∑ i, A i = 1) (hdist : Function.Injective α)
    (hBV : X.BoundedVariation) (hdrift : X.drift = c)
    (hν : X.ν = volume.withDensity (fun y : ℝ => if y < 0 then
      ENNReal.ofReal (l * ∑ i, A i * α i * Real.exp (α i*y)) else 0))
    (hprofit : l * (∑ i, A i / α i) < c)
    (hx : 0 ≤ x) (hb : 0 ≤ b) :
    let ψ := hyperExponent c l A α
    (∀ θ ≥ (0 : ℝ), X.ψ θ = ψ θ) ∧
    ∃ θ ρ : Fin (n+2) → ℝ,
      Function.Injective θ ∧ Function.Injective ρ ∧
      θ 0 = p ∧ ρ 0 = r ∧
      (∀ i, i ≠ 0 → θ i < 0 ∧ ρ i < 0) ∧
      (∀ i j, θ i ≠ -α j ∧ ρ i ≠ -α j) ∧
      (∀ i, ψ (θ i) = q ∧ ψ (ρ i) - δ*ρ i = q) ∧
      (∀ i j, θ i ≠ ρ j) ∧
      (∀ t : ℝ, (∀ j, t ≠ -α j) →
        ((ψ t = q ↔ ∃ i, t = θ i) ∧
          (ψ t - δ*t = q ↔ ∃ i, t = ρ i))) ∧
      (∀ i, deriv ψ (θ i) ≠ 0 ∧ deriv ψ (ρ i) - δ ≠ 0) ∧
      let D := fun i => 1 / deriv ψ (θ i)
      let E := fun j => 1 / (deriv ψ (ρ j) - δ)
      let F := r * ∑ i, D i * θ i * Real.exp (θ i*b) / (r-θ i)
      (∀ t ≥ (0 : ℝ), W t = ∑ i, D i * Real.exp (θ i*t)) ∧
      (∀ t ≥ (0 : ℝ), V t = ∑ j, E j * Real.exp (ρ j*t)) ∧
      0 < F ∧
      ((∑ i, E 0 / (ρ 0-θ i) * D i * θ i * Real.exp (θ i*b))/F -
        E 0 / ρ 0 = 0) ∧
      ENNReal.ofReal δ * occupation P U q (lower U 0) (Ioi b) =
        ENNReal.ofReal (if x ≤ b then (∑ i, D i * Real.exp (θ i*x))/F
          else δ/q + δ * ∑ j, ((∑ i, E j / (ρ j-θ i) * D i * θ i *
            Real.exp (θ i*b))/F - E j/ρ j)*Real.exp (ρ j*(x-b))) := by sorry
