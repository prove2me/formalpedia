-- Prove2me | Theorems.hex_31.hex_f4.Thm_BKMultiUnit_theorem_5_2
-- name    : BKMultiUnit.theorem_5_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:28:55.059469+00:00
-- url     : https://prove2.me/theorems/31f49efc-fc3b-5b96-91ba-7bc1f349bcbf
-- title:
--   Theorem 5.2 — asymptotic optimal competition complexity of the Supply-Limiting VCG, achieved by s = ⌈Γ⌈αn⌉⌉ (corrected: atom-tolerant class)
-- statement:
--   **Theorem 5.2 (Competition complexity in large market).** For any $\lambda\in[0,1]$, $\alpha\in(0,1]$ and $\Gamma\in(0,1)$, the asymptotic optimal competition complexity of the Supply-Limiting VCG Auction, $\mathrm{CC}^{SL}_{(\infty)}(\alpha,\mathcal F_{(\lambda\text{-Reg})},\Gamma)=\lim_{n\to\infty}\mathrm{CC}^{SL}(\lceil\alpha n\rceil,n,\mathcal F_{(\lambda\text{-Reg})},\Gamma)/n$, exists and
--   $$\mathrm{CC}^{SL}_{(\infty)}(\alpha,\mathcal F_{(\lambda\text{-Reg})},\Gamma)=\left(\alpha\Gamma\left(\frac{\lambda}{\alpha}(1-\lambda)^{\frac{1-\lambda}{\lambda}}+1\right)^{\frac1\lambda}-1\right)^+\cdot\mathbb 1\left\{\alpha\ge(1-\lambda)^{\frac1\lambda}\right\}\quad(\lambda\in(0,1]).$$
--   This value is achieved by setting the supply $s=\lceil\Gamma\lceil\alpha n\rceil\rceil$: the competition complexity with that fixed supply has the same asymptotic value. For MHR distributions ($\lambda=0$) the value is $\bigl(\alpha\Gamma e^{1/(e\alpha)}-1\bigr)^+\mathbb 1\{\alpha\ge1/e\}$, again achieved by $s=\lceil\Gamma\lceil\alpha n\rceil\rceil$. For regular distributions ($\lambda=1$), $\mathrm{CC}^{SL}_{(\infty)}(\alpha,\mathcal F_{Reg},\Gamma)=(\alpha\Gamma+\Gamma-1)^+$.
--
--   Differences from the source:
--   - correction: λ-regular / MHR distributions are defined for distributions with a density f (PDF p. 8: "We assume that F has a probability density function"), via λ·v − (1−F(v))/f(v) non-decreasing (p. 9) → lambdaRegClass λ: probability measures on [0,∞) with v ↦ S(v)^{−λ} (resp. −log S(v) at λ = 0) convex on {v ≥ 0 : S(v) > 0}, S(v) = Pr[x ≥ v] (published SinglePointPricing.Det.IsAlphaSR (1−λ)), plus a monopoly price in the support; no density required, so an atom at the top of the support is allowed; reason: the paper's own worst-case distributions F_(0,r), F_(λ,r) (Definitions 3.1, 4.1) have an atom of mass 1/r at r and are asserted to lie in F_MHR / F_(λ-Reg) (PDF pp. 12, 15); with the density requirement F_TEXP ⊄ F_MHR and the worst-case reduction compares against a class that does not contain its own extremal distributions. For distributions with a density the two conditions coincide ((S^{−λ})'' = λS^{−λ}(h' + λh²), h = f/S); the class only adds distributions with a top atom. Excluded cases: none of the paper's distributions
--   - encoding: "CC^SL_(∞)(α, 𝓕, Γ) = value … which is achieved by setting supply s = ⌈Γ·⌈α·n⌉⌉" → HasAsymptoticCC of CC^SL(⌈αn⌉₊, n, 𝓕, Γ), and HasAsymptoticCC of the fixed-supply complexity ccSLSupply ⌈Γ⌈αn⌉₊⌉₊ with the same value; reason: CC^SL lies in ℕ∞; "achieved by s" means the supply s_n = ⌈Γ⌈αn⌉⌉ attains the optimal asymptotic value, i.e. the competition complexity with that supply (the paper's CC^SL(s, m, n, 𝓕, Γ), p. 48) has the same limit
--   - encoding: the general formula for λ ∈ [0,1], with λ = 0 read as the limit λ → 0 (footnote 8, p. 15), and the printed MHR (λ = 0) and regular (λ = 1) forms → the general formula for λ ∈ (0, 1], plus separate clauses for the printed λ = 0 and λ = 1 forms; reason: Lean's rpow at λ = 0 (1/0 = 0) is not the paper's limit; the printed λ = 0 form is that limit, so every printed clause is stated
--   - encoding: RevOPT_{m:n}(F): revenue of the Bayesian-Optimal Mechanism with a (unspecified) monopoly reserve r* (Lemma 2.1) → revOPT m n μ = supremum over all monopoly reserves r of the mechanism's revenue revOPTWith m n μ r; reason: for the paper's distributions every monopoly reserve gives the same optimal revenue, so the supremum is that common value
--   - encoding: CC = min{k ∈ ℕ : …}, ∞ if no k works; revenues are expectations → compComplexity / ccSL in ℕ∞ (infimum over k ∈ ℕ, ⊤ when empty); revenues are ℝ≥0∞ lower integrals over the product law μ^N, Γ enters as ENNReal.ofReal Γ; reason: Lean convention for the paper's min-or-∞ and for non-negative expectations; same instances
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Theorem 5.2, p. 26

import Mathlib
import Definitions.hex_1f.hex_bc.Def_BKMultiUnit_ccSL
import Definitions.hex_a1.hex_db.Def_BKMultiUnit_ccSLSupply
import Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass
import Definitions.hex_ec.hex_01.Def_BKMultiUnit_HasAsymptoticCC

open MeasureTheory

namespace BKMultiUnit

/-- **Theorem 5.2** (Competition complexity in large market; Babaioff, Feng and Luo,
arXiv:2602.11959v1, Theorem 5.2, p. 26 (PDF p. 26)). For any `λ ∈ [0, 1]`, `α ∈ (0, 1]` and
`Γ ∈ (0, 1)`, the asymptotic optimal competition complexity of the Supply-Limiting VCG Auction is
`CC^SL_(∞)(α, F_(λ-Reg), Γ) = (α · Γ · ((λ/α) (1 − λ)^{(1−λ)/λ} + 1)^{1/λ} − 1)^+ · 1{α ≥ (1 − λ)^{1/λ}}`,
which is achieved by setting supply `s = ⌈Γ · ⌈α · n⌉⌉`; for MHR (`λ = 0`)
`CC^SL_(∞)(α, F_MHR, Γ) = (α · Γ · e^{1/(eα)} − 1)^+ · 1{α ≥ 1/e}` and for regular distributions
(`λ = 1`) `CC^SL_(∞)(α, F_Reg, Γ) = (α · Γ + Γ − 1)^+`.

Formalization Note. `CC^SL_(∞) = L` is `HasAsymptoticCC (fun n => CC^SL(⌈α n⌉, n, 𝓕, Γ)) L`. "Achieved
by setting supply `s = ⌈Γ⌈αn⌉⌉`" is asserted as: the competition complexity with that fixed supply
(`ccSLSupply`) has the same asymptotic value. The general formula (with its supply clause) is
asserted for `λ ∈ (0, 1]`; `λ = 0` is its limit (footnote 8), the printed MHR form, asserted with its
supply clause; the third clause is the printed `λ = 1` form. -/
theorem theorem_5_2 (α Γ : ℝ) (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hΓ : Γ ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ lam ∈ Set.Ioc (0 : ℝ) 1,
      HasAsymptoticCC (fun n : ℕ => ccSL ⌈α * n⌉₊ n (lambdaRegClass lam) Γ)
          (max (α * Γ * (lam / α * (1 - lam) ^ ((1 - lam) / lam) + 1) ^ (1 / lam) - 1) 0 *
            if (1 - lam) ^ (1 / lam) ≤ α then 1 else 0) ∧
        HasAsymptoticCC
          (fun n : ℕ => ccSLSupply ⌈Γ * (⌈α * n⌉₊ : ℝ)⌉₊ ⌈α * n⌉₊ n (lambdaRegClass lam) Γ)
          (max (α * Γ * (lam / α * (1 - lam) ^ ((1 - lam) / lam) + 1) ^ (1 / lam) - 1) 0 *
            if (1 - lam) ^ (1 / lam) ≤ α then 1 else 0)) ∧
    (HasAsymptoticCC (fun n : ℕ => ccSL ⌈α * n⌉₊ n (lambdaRegClass 0) Γ)
          (max (α * Γ * Real.exp (1 / (Real.exp 1 * α)) - 1) 0 *
            if 1 / Real.exp 1 ≤ α then 1 else 0) ∧
        HasAsymptoticCC
          (fun n : ℕ => ccSLSupply ⌈Γ * (⌈α * n⌉₊ : ℝ)⌉₊ ⌈α * n⌉₊ n (lambdaRegClass 0) Γ)
          (max (α * Γ * Real.exp (1 / (Real.exp 1 * α)) - 1) 0 *
            if 1 / Real.exp 1 ≤ α then 1 else 0)) ∧
    HasAsymptoticCC (fun n : ℕ => ccSL ⌈α * n⌉₊ n (lambdaRegClass 1) Γ)
        (max (α * Γ + Γ - 1) 0) := by sorry

end BKMultiUnit
