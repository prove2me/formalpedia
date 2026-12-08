-- Prove2me | Theorems.hex_11.hex_c0.Thm_OneHalfDeFinetti_theorem_II_10
-- name    : OneHalfDeFinetti.theorem_II_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:17.774307+00:00
-- url     : https://prove2.me/theorems/11c07ab5-3d95-5ed1-8b0a-7082f9f4c945
-- title:
--   Theorem II.10 (corrected: $k_n\to\infty$ in the regime $k=o(n)$): lower bounds $\tfrac1{\sqrt{2\pi e}}\tfrac kn$ and $\varphi(\alpha)$ on the distance to $\mathcal P^k(\mathbb C^2)$
-- statement:
--   There are unit vectors $\Psi_n\in\operatorname{Sym}^n(\mathbb C^2)$, one for each $n$, such that with $D(\Psi_n,k)=\inf_{\tau\in\mathcal P^k(\mathbb C^2)}\tfrac12\|\operatorname{tr}_{n-k}|\Psi_n\rangle\langle\Psi_n|-\tau\|_1$:
--
--   (a) for every sequence $k_n\le n$ with $k_n/n\to0$ and $k_n\to\infty$ and every $\varepsilon>0$, eventually $D(\Psi_n,k_n)\ge\big(\tfrac1{\sqrt{2\pi e}}-\varepsilon\big)\tfrac{k_n}n$, i.e. $D\ge\tfrac1{\sqrt{2\pi e}}\tfrac kn+o(\tfrac kn)$;
--
--   (b) for every $\alpha\in(0,\tfrac12)$, every sequence $k_n\le n$ with $k_n/n\to\alpha$ and every $\varepsilon>0$, eventually $D(\Psi_n,k_n)\ge\varphi(\alpha)-\varepsilon$, i.e. $D\ge\varphi(\alpha)+o(1)$, where $\varphi(\alpha)=\frac1{2\sqrt{2\pi}}\int_{\mathbb R}|1-(1-\alpha)^{1/2}e^{\alpha u^2/2}|e^{-u^2/2}du$.
--
--   Differences from the source:
--   - correction: regime k = o(n) (any k_n with k_n/n → 0) → k_n/n → 0 and k_n → ∞; reason: the literal statement fails for bounded k: for k ≡ 1, P^1(C²) contains every state, so D = 0 < (1/√(2πe))/n + o(1/n) for large n; the constant 1/√(2πe) comes from the Gaussian asymptotics of the Diaconis–Freedman bound [15], which needs k → ∞. Excluded: sequences k_n that do not tend to infinity
--   - reading: "There is a state |Ψ⟩ ∈ Sym^n(C²)" before both regimes → one family Ψ_n, chosen before the sequences k_n and the same for both regimes; reason: the proof takes Ψ from the Diaconis–Freedman urn distribution, which depends on n only
--   - reading: lower bounded by X + o(Y) as n → ∞ → for every ε > 0, eventually D ≥ X − εY (with Y = k_n/n, resp. 1); reason: the standard meaning of a one-sided bound with an o-term
--   - encoding: distance of ξ^k to P^k → infimum of ½‖ξ^k − τ‖₁ over τ ∈ tensorPowMix (Fin 2) k (distPk); reason: P^k in convex-hull form (compact generating set, Carathéodory); first k sites kept, immaterial for symmetric Ψ
-- source:
--   arXiv:quant-ph/0602130v4, Theorem II.10, p. 5

import Mathlib
import Definitions.hex_f7.hex_62.Def_ArgmaxDeFinetti_Supplement_sepT
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry
import Definitions.hex_f9.hex_db.Def_ArgmaxDeFinetti_vnorm
import Definitions.hex_1a.hex_13.Def_OneHalfDeFinetti_Optimality

set_option autoImplicit false

open Matrix ArgmaxDeFinetti.Supplement
open scoped Kronecker ComplexConjugate

namespace OneHalfDeFinetti

/-- **Theorem II.10** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 5). There is a family of unit vectors `Ψ_n ∈ Sym^n(ℂ²)` (one for each `n`) such that the
distance `D(Ψ_n, k) = inf_{τ ∈ P^k(ℂ²)} ‖tr_{n−k}|Ψ_n⟩⟨Ψ_n| − τ‖` satisfies
(a) `D(Ψ_n, k_n) ≥ (1/√(2πe)) k_n/n + o(k_n/n)` whenever `k_n ≤ n`, `k_n/n → 0` and `k_n → ∞`, and
(b) `D(Ψ_n, k_n) ≥ φ(α) + o(1)` whenever `k_n ≤ n` and `k_n/n → α ∈ (0, 1/2)`.
Each bound is stated in the form: for every `ε > 0`, eventually `D ≥ (c − ε)·k_n/n`, resp. `D ≥ φ(α) − ε`. -/
theorem theorem_II_10 :
    ∃ Ψ : (n : ℕ) → (Fin n → Fin 2) → ℂ,
      (∀ n, ArgmaxDeFinetti.vnorm (Ψ n) = 1 ∧ IsSymVec (Ψ n)) ∧
      (∀ k : ℕ → ℕ, (∀ n, k n ≤ n) →
        Filter.Tendsto (fun n => (k n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) →
        Filter.Tendsto k Filter.atTop Filter.atTop →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
          (1 / Real.sqrt (2 * Real.pi * Real.exp 1) - ε) * ((k n : ℝ) / (n : ℝ)) ≤ distPk (Ψ n) (k n)) ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ k : ℕ → ℕ, (∀ n, k n ≤ n) →
        Filter.Tendsto (fun n => (k n : ℝ) / (n : ℝ)) Filter.atTop (nhds α) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, phiDF α - ε ≤ distPk (Ψ n) (k n)) := by sorry

end OneHalfDeFinetti
