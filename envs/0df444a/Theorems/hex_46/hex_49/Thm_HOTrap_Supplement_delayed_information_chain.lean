-- Prove2me | Theorems.hex_46.hex_49.Thm_HOTrap_Supplement_delayed_information_chain
-- name    : HOTrap.Supplement.delayed_information_chain
-- status  : Proved
-- author  : @Huanjian Zhou
-- created : 2026-12-08T14:56:57.156808+00:00
-- url     : https://prove2.me/theorems/4649a938-e329-577d-9ce6-06517e80dac9
-- title:
--   Lemmas 6.10–6.12 — the delayed-information chain is regular and hard for deterministic first-order algorithms
-- statement:
--   Fix an integer $p\ge2$. There are constants $C_{\mathrm{sm}},C_{\mathrm{gap}},C_p,c_0,C_{\mathrm{dim}}>0$ and $\kappa_0\ge4$, depending only on $p$, with the following property.
--
--   Let $\varepsilon>0$ be the target accuracy, $\mu>0$ the lower spectral scale and $\kappa\ge\kappa_0$ the condition number, so that $\bar L=\kappa\mu$ is the upper spectral scale. Let $N\ge1$ be the number of phases, $t=\lfloor c_0\sqrt{\kappa}\rfloor\ge1$ the delay per phase and $T=Nt$ the total delay. Suppose the phase dimension $M$ and the ambient dimension $d$ satisfy
--
--   $$
--   M\ \ge\ C_{\mathrm{dim}}\Bigl\{T^2+\kappa\bigl[T+\log\bigl(12NT(T+2)\bigr)\bigr]\Bigr\},\qquad d\ \ge\ NM .
--   $$
--
--   Then there is a probability distribution $\mathcal D$ on functions $f:\mathbb R^d\to\mathbb R$ with the following two properties.
--
--   **Regularity and initial gap (Lemma 6.12).** Every function $f$ of the family is $C^\infty$, coercive and nonnegative, and
--
--   $$
--   \operatorname{Lip}(\nabla f)\le\kappa\mu+C_{\mathrm{sm}}\mu,\qquad
--   \operatorname{Lip}(\nabla^pf)\le C_p\,\frac{\mu^p}{\varepsilon^{p-1}},\qquad
--   f(0)-\inf_{x}f(x)\le C_{\mathrm{gap}}\,N\,\frac{\varepsilon^2}{\mu}.
--   $$
--
--   **Hardness for deterministic algorithms (Lemmas 6.10 and 6.11, Eq. (52)).** Consider any deterministic algorithm that makes at most $T-1$ queries to the exact oracle $x\mapsto(f(x),\nabla f(x))$, each query point being a Borel function of the earlier responses, and that returns a point $x^{\mathrm{out}}$ which is a Borel function of all responses and need not have been queried. Then
--
--   $$
--   \Pr_{f\sim\mathcal D}\Bigl(\bigl\|\nabla f(x^{\mathrm{out}})\bigr\|_2\le\varepsilon\Bigr)\ \le\ \frac1{12}.
--   $$
--
--   In the paper $\mathcal D$ is the law of the delayed-information chain. With $\rho=\varepsilon/\mu$, the chain on $z=(z_1,\dots,z_N)\in(\mathbb R^M)^N$ is
--
--   $$
--   F_{\mathbf A,\mathbf b}(z)=\sum_{s=1}^N\tfrac12\,z_s^\top A_sz_s-\Phi_1(z_1)-\sum_{s=2}^NG_{s-1}(z_{s-1})\,\Phi_s(z_s),
--   $$
--
--   where $\Phi_s$ is a positive clipped linear forcing with right-hand side $b_s$, and $G_s$ is a smooth gate equal to one within distance $2\rho$ of the target $x_s^\star=A_s^{-1}b_s$ and equal to zero outside distance $3\rho$. The chain is extended to $\mathbb R^d$ by adding $\tfrac\mu2\|u\|_2^2$ in the remaining coordinates, and it is shifted by the constant $6B_0C_RN\varepsilon^2/\mu$ ($B_0=512$, $C_R$ the clipping constant of Eq. (35)), which makes it nonnegative. The phase data $(A_s,b_s)_{s\le N}$ are independent; each $A_s$ is a Haar-rotated matrix with a replicated spectrum in $[\mu,\kappa\mu]$ and each $b_s$ is uniform on the sphere of radius $B_0\varepsilon$, conditioned on $16\rho\le\|x_s^\star\|_2\le B_0\rho$. An $\varepsilon$-stationary point lies within $2\rho$ of every target (Lemma 6.11), and an output computed from fewer than $T$ queries lies within $3\rho$ of every target with probability at most $1/12$ (Lemma 6.10).
--
--   This statement is the structural input of the randomized first-order lower bounds of the paper. Theorem 6.1 follows from it with $\mu=c_\mu\gamma_p(\varepsilon)$, $\kappa=L_1/(2\mu)$ and $N=\lfloor c_N\Delta\mu/\varepsilon^2\rfloor$, and Theorem 6.5 uses a different choice of $\kappa$. In both cases the bound for randomized algorithms is obtained by averaging over the seed.
--
--   **Formalization Note.** The Lean statement asserts the existence of a probability space $(\Theta,\nu)$ and a family $(f_\theta)_{\theta\in\Theta}$ with these properties, and does not fix the construction. The value $f_\theta(x)$ and the gradient $\nabla f_\theta(x)$ are required to be jointly measurable in $(\theta,x)$; this makes the success event measurable and is what the averaging over the seed uses. A deterministic algorithm is a `RandomFOAlg` whose seed space is the one-point type, and "at most $T-1$ queries" is `A.budget + 1 ≤ N * t`. The Lipschitz bounds are memberships in `HolderClass 1 1` and `HolderClass p 1`, smoothness is `ContDiff ℝ ∞`, and the gap is stated as $f(0)-f(y)\le C_{\mathrm{gap}}N\varepsilon^2/\mu$ for every $y$. The constants are allowed to depend on $p$.
-- source:
--   Zhou–Sugiyama–Suzuki, Finding Stationary Points under Higher-Order Smoothness: Trapping Algorithms and First-Order Lower Bounds, https://arxiv.org/abs/2610.02791, Sections 6.1–6.2, pp.36–43: chain Eqs. (34)–(38), phase law Eqs. (44)–(47), Lemma 6.10 (Eq. (50), p.41), Lemma 6.11 (Eq. (51), p.42), Lemma 6.12 (p.42), combined in Eq. (52) (p.43); nonnegativity shift in the proof of Theorem 6.5, Appendix E.7, p.108

import Mathlib
import Definitions.hex_4f.hex_d4.Def_HOTrap_HolderClass
import Definitions.hex_eb.hex_65.Def_HOTrap_Supplement_RandomFOAlg
import Definitions.hex_5c.hex_d1.Def_HOTrap_Supplement_effectiveCurvature

namespace HOTrap.Supplement

/-- **The delayed-information chain (Lemmas 6.10, 6.11 and 6.12 combined).**
Zhou--Sugiyama--Suzuki, *Finding Stationary Points under Higher-Order Smoothness: Trapping
Algorithms and First-Order Lower Bounds*, arXiv:2610.02791, Sections 6.1--6.2, pp.36--43: the
chain of Eqs. (34)--(38) with the phase law of Eqs. (44)--(47), Lemma 6.10 (Eq. (50)),
Lemma 6.11 (Eq. (51)) and Lemma 6.12, combined in Eq. (52); the nonnegativity shift is in the
proof of Theorem 6.5, Appendix E.7, p.108.

For a lower spectral scale `μ`, a condition number `κ ≥ κ₀`, `N` phases, the delay
`t = ⌊c₀ √κ⌋ ≥ 1`, a phase dimension `M ≥ C_dim (T² + κ (T + log (12 N T (T + 2))))` with
`T = N t`, and an ambient dimension `d ≥ N M`, there is a probability distribution on functions
`ℝ^d → ℝ` whose members are smooth, coercive and nonnegative, have `Lip(∇f) ≤ κ μ + C_sm μ`,
`Lip(∇^p f) ≤ C_p μ^p / ε^(p-1)` and initial gap at most `C_gap N ε² / μ`, and on which every
deterministic exact first-order algorithm with at most `T - 1` queries returns an
`ε`-stationary point with probability at most `1/12`.

**Formalization Note.** The statement is existential in the distribution: in the paper it is the
law of the shifted chain `F^{(d)}_{A,b} + 6 B₀ C_R N ε² / μ` under `(A_s, b_s) ~ P_ph^{⊗N}`.
`κ μ` is the upper spectral scale (`L₁ / 2` in Theorem 6.1).  A deterministic algorithm is a
`RandomFOAlg` with the one-point seed space, and "at most `T - 1` queries" is
`A.budget + 1 ≤ N * t`.  The two measurability clauses say that the value and the gradient are
jointly measurable in the instance and the point; they make the success event measurable and are
what the averaging over the seed of a randomized algorithm uses.  The constants may depend on
`p`. -/
theorem delayed_information_chain (p : ℕ) (hp : 2 ≤ p) :
    ∃ Csm Cgap Cp c₀ κ₀ Cdim : ℝ,
      0 < Csm ∧ 0 < Cgap ∧ 0 < Cp ∧ 0 < c₀ ∧ 4 ≤ κ₀ ∧ 0 < Cdim ∧
      ∀ ε μ κ : ℝ, 0 < ε → 0 < μ → κ₀ ≤ κ →
        ∀ N t M d : ℕ, 1 ≤ N → t = ⌊c₀ * Real.sqrt κ⌋₊ → 1 ≤ t →
          Cdim * (((N * t : ℕ) : ℝ) ^ 2 + κ * (((N * t : ℕ) : ℝ) +
            Real.log (12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2)))) ≤ (M : ℝ) →
          N * M ≤ d →
          ∃ (Θ : Type) (_ : MeasurableSpace Θ) (ν : MeasureTheory.Measure Θ)
            (_ : MeasureTheory.IsProbabilityMeasure ν)
            (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ),
            Measurable (fun q : Θ × EuclideanSpace ℝ (Fin d) => f q.1 q.2) ∧
            Measurable (fun q : Θ × EuclideanSpace ℝ (Fin d) => gradient (f q.1) q.2) ∧
            (∀ θ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f θ) ∧ IsCoercive (f θ) ∧
              HOTrap.HolderClass 1 1 (κ * μ + Csm * μ) (f θ) ∧
              HOTrap.HolderClass p 1 (Cp * μ ^ p / ε ^ (p - 1)) (f θ) ∧
              (∀ x, 0 ≤ f θ x) ∧
              (∀ y, f θ 0 - f θ y ≤ Cgap * (N : ℝ) * ε ^ 2 / μ)) ∧
            ∀ A : RandomFOAlg d Unit, A.budget + 1 ≤ N * t →
              ν.real {θ | ‖gradient (f θ) (A.run (f θ) ())‖ ≤ ε} ≤ 1 / 12 := by sorry

end HOTrap.Supplement
