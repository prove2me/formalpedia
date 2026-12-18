-- Prove2me | Theorems.hex_0e.hex_0a.Thm_SimpleDynMech_theorem_1
-- name    : SimpleDynMech.theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:59:26.782174+00:00
-- url     : https://prove2.me/theorems/0e0aef23-bfdc-573a-a814-9fb9e5e55983
-- title:
--   Theorem 1 (corrected: lottery quantity c_t is the winning probability times the lottery demand) — a price plus a lottery per period is optimal among all anonymous mechanisms
-- statement:
--   In every multi-period market (any $T$, any finite measure $\mu$ with densities $f_t$, weakly decreasing discount factors $\delta_t\in(0,1]$, any inventory $I\ge0$) there is a mechanism achieving the optimal revenue among all anonymous mechanisms — a feasible mechanism $M$ with $\mathrm{rev}(M')\le\mathrm{rev}(M)$ for every feasible anonymous mechanism $M'$ — such that in every period $t\in[T]$ the seller offers the good for some price $p_t$ and a quantity $c_t$ of the good in a lottery for some price $\bar p_t<p_t$: every buyer present waits, enters the lottery (winning with probability $\rho_t\in[0,1]$ and paying the lottery price $\bar p_t$ only if he wins, so his expected payment is $\rho_t\bar p_t$) or buys at $p_t$, each type's choice is a best one of these three options, and $c_t=\rho_t\int_{[0,1]}\mathbf 1\{v\text{ enters the lottery}\}\,f^*_t(v)\,d\mu(v)$.
--
--   Differences from the source:
--   - encoding: periods t ∈ {1,…,T}, U_{T+1} ≡ 0 → periods t ∈ {0,…,T−1} (ℕ, t < T), utility M T ≡ 0; reason: Lean index base; a shift by one, same instances
--   - encoding: finite measure μ on [0,1], F_t(v) = ∫_0^v f_t dμ, total mass 1 → finite μ on ℝ with every integral over [0,1]; the market is the data (μ, f_t ≥ 0 on [0,1], ∫_{[0,1]} f_t dμ = 1); reason: only the restriction of μ to [0,1] enters; the paper's WLOG representation (p. 9) is taken as the definition
--   - encoding: mechanisms r_t, p_t : [0,1] → [0,1] whose revenue and sold mass are integrals against μ → r_t, p_t μ-a.e. measurable on [0,1] (IsAEMeasurableMech, part of IsFeasible); reason: the integrals (rev) and the inventory constraint of (RM) presuppose measurability; a.e.-measurability is the weakest condition under which they are defined
--   - reading: optimal revenue among all anonymous mechanisms → revenue M' ≤ revenue M for every M' with IsFeasible M' (direct form satisfying (IC), (VP) and the inventory constraint of (RM)), M itself feasible; reason: revelation principle (pp. 9–10), the paper's standing convention that every mechanism satisfies (VP) (p. 10), and problem (RM) (p. 11)
--   - reading: a lottery of a quantity c_t of the good for some price p̄_t < p_t → menu option (ρ, ρ·p̄) for winning probability ρ ∈ [0,1] with p̄ < p_t, p̄ the per-unit price paid by a winner; reason: Section 5 (ii) (p. 22) makes every payment at the moment the buyer gets the item, and Examples 2 and 3 (pp. 4–6) offer c_i copies 'for a price of p_i' with only the winners paying (Example 3: revenue 5/6 + (1/2)(2/3) = 7/6); the expected payment ρ·p̄ is the proof's p^ℓ_t (p. 18)
--   - correction: lottery inventory I^ℓ_t = (1/r^ℓ_t)·∫ 1{r*_t(v) = r^ℓ_t} f*_t dμ (proof, p. 18) → c_t = lotteryQuantity = ρ·∫_{[0,1]} 1{v enters the lottery} f*_t dμ; reason: typo: the preceding sentence on p. 18 requires the winning probability to be exactly r^ℓ_t, which needs quantity r^ℓ_t × demand; dividing gives a probability above 1 (e.g. r^ℓ_t = 1/2 and demand 1 give quantity 2 for mass 1 of entrants). No case excluded.
--   - reading: the seller offers the price p_t and the lottery in period t → the direct mechanism takes one of the offered options at every v ∈ [0,1], and the option it assigns is a best one of the offered menu for that type; reason: an offered option is available to every buyer; the paper's construction (pp. 17–18) makes the assigned choice optimal (footnote 8: r*_t is an equilibrium)
-- source:
--   Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms, arXiv:2410.11738v1, Theorem 1, p. 3

import Mathlib
import Definitions.hex_fc.hex_d2.Def_SimpleDynMech_MenuShapes

namespace SimpleDynMech

/-- **Theorem 1** (Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms,
arXiv:2410.11738v1, Theorem 1, p. 3). In every multi-period market there is a mechanism achieving
the optimal revenue among all anonymous mechanisms, where in every period `t` the seller first
offers the good for some price `p_t` and then offers a quantity `c_t` of the good in a lottery for
some price `p̄_t < p_t`.

**Formalization Note.**
* "Every multi-period market": every `m : Market` (any `T`, any finite `μ` with atoms allowed, any
  densities, weakly decreasing `δ_t ∈ (0,1]`, any inventory `I ≥ 0`).
* "Achieving the optimal revenue among all anonymous mechanisms": `M` is feasible for (RM)
  (`IsFeasible`: a.e.-measurable, (IC), (VP), inventory) and `revenue M' ≤ revenue M` for every
  feasible `M'`; the optimum is attained.
* "Price `p_t` plus a lottery of `c_t` at `p̄_t < p_t`": `IsPriceLotteryMech M` (see
  `Def_SimpleDynMech_MenuShapes`): the lottery price `p̄_t` is paid by a winner (Section 5 (ii),
  p. 22; Examples 2 and 3, pp. 4–6), so a lottery entrant who wins with probability `ρ_t` has
  expected payment `ρ_t · p̄_t` (the proof's `p^ℓ_t`, p. 18); `p̄_t` is compared with the price
  `p_t` (the proof's `p^h_t`); `c_t` is the winning probability times the lottery demand (the
  `1/r^ℓ_t` of p. 18 is a typo), and every type's assigned option is a best option of the offered
  menu. -/
theorem theorem_1 (m : Market) :
    ∃ M : Mechanism m, IsFeasible M ∧ (∀ M' : Mechanism m, IsFeasible M' → revenue M' ≤ revenue M) ∧
      IsPriceLotteryMech M := by sorry

end SimpleDynMech
