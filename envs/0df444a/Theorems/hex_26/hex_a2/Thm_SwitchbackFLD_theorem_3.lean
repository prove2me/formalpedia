-- Prove2me | Theorems.hex_26.hex_a2.Thm_SwitchbackFLD_theorem_3
-- name    : SwitchbackFLD.theorem_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:01:46.334685+00:00
-- url     : https://prove2.me/theorems/26a299c7-75ad-5af1-97bf-74d56724ed4a
-- title:
--   Theorem 3 — two-price nonidentification: no estimator is asymptotically unbiased (corrected: classes with 0 < Γ, H ≥ 1 and ϵ0 < min(p*, V − p*))
-- statement:
--   **Theorem 3 (Two-Price Nonidentification).** Let $p^*\in(0,V)$ and $q\in(0,1)$, and use the two-price design $S=(p^*,p^*-\epsilon)$, $q=(1-q,q)$. Consider the class of demand-generating processes with buyer beliefs satisfying Assumption 5 and satisfying Assumptions 1, 3 and 4 (and Assumption 2, which defines $d(p^*)$) with common constants $\Gamma<1$ and $d_0,\rho,\epsilon_0,H>0$. Suppose moreover $\Gamma>0$, $H\ge1$ and $\epsilon_0<\min(p^*,V-p^*)$. Then no estimator is asymptotically unbiased over this class. An estimator here is any function of the design parameters, the horizon $T$, the prices $p_1,\dots,p_T$, the total sales $C_1,\dots,C_T$ and the same-day sales $N_1,\dots,N_T$. This covers both the seller who observes only total sales (an estimator that ignores $N$) and the one who also observes same-day sales.
--
--   Differences from the source:
--   - correction: every class of constants satisfying Assumptions 1, 3, 4 (Γ < 1; H, d0, ρ, ϵ0 > 0) → additionally 0 < Γ, 1 ≤ H and ϵ0 < min(p*, V − p*); reason: for Γ ≤ 0 or H < 1 the class is empty (no patience in [0, Γ); ∫µ_t dν = 1 forces H ≥ 1), and for ϵ0 > V with ρ < 4/V² no demand on [0, V] has |D″| < ρ on the ϵ0-neighbourhood; then every estimator is vacuously asymptotically unbiased and the printed claim is false (DISPROOF.md). The added conditions give the proof (p. 35, footnote 6) its room: 0 < γ1 < γ2 < Γ, density 1 ≤ H, and locally linear demands with smooth tails inside (0, V); nonempty classes with ϵ0 ≥ min(p*, V − p*) are neither proved by that construction nor refuted and are left out (HARD.md)
--   - generalization: the class satisfies Assumptions 1, 3, 4 → the class also satisfies Assumption 2; reason: a smaller class makes 'no estimator is asymptotically unbiased' stronger, so the Lean statement implies the printed one; d(p*) = D′(p*) needs D, and the paper's construction is stationary and satisfies Assumption 2
--   - reading: fixed post-experiment price beliefs, arbitrary (p. 14) → post-experiment beliefs arbitrary and allowed to depend on the design (S, q, δ); reason: Assumption 5 ties beliefs to the design, and the paper's own construction (proof of Theorem 3, p. 34) uses buyers who believe the current two-price randomization continues after the experiment; Lemma 2's bound is uniform in beliefs
-- source:
--   Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with Forward-Looking Demand, arXiv:2410.14904v2, Theorem 3, p. 18 (proof pp. 34–36)

import Mathlib
import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators

namespace SwitchbackFLD

/-- **Theorem 3** (Two-Price Nonidentification) (Wu, Johari, Syrgkanis and Weintraub, Switchback
Price Experiments with Forward-Looking Demand, arXiv:2410.14904v2, Theorem 3, p. 18). Let
`p* ∈ (0, V)`. Suppose buyer beliefs satisfy Assumption 5, and the demand-generating process
satisfies Assumptions 1, 3, and 4. No estimator is asymptotically unbiased. This holds whether
the seller observes only total sales `C_t` in each period or also observes same-day sales `N_t`.

**Formalization Note.**
* Two-price design `S = (p*, p* − ϵ)`, `q = (1 − q, q)` for any fixed `q ∈ (0,1)`; the
  perturbation bound is the gap `ϵ`. An estimator is any function `est ϵ δ T p C N` of the
  design parameters and the observed data: horizon `T`, prices `p_1..p_T`, total sales
  `C_1..C_T` and same-day sales `N_1..N_T` (index `j` is period `j + 1`). An estimator that
  ignores `N` is a total-sales-only estimator, so this statement covers both clauses.
* The class is `InClass` (Assumptions 1–4 with common constants, Assumption 5, footnote 5).
  Assumption 4's constants are positive (p. 12), hence `0 < d0, ρ, ϵ0` (and `H > 0`, implied by
  `1 ≤ H`).
* **Correction** (DISPROOF.md). As printed the theorem is false for constants that admit no
  process: then every estimator is vacuously asymptotically unbiased. `0 < Γ` (otherwise no
  patience `γ ∈ [0, Γ)` exists) and `1 ≤ H` (the density bound must allow `∫ µ_t dν = 1`) are
  necessary; `ϵ0 < min(p*, V − p*)` leaves room inside `(0, V)` for the locally linear demands
  with smooth tails of the proof (p. 35, footnote 6). Without it, for small `ρ` and `ϵ0 > V`
  no value distribution on `[0, V]` has `|D″| < ρ` on the `ϵ0`-neighbourhood of `p*`.
* Assumption 2 is also imposed on the class (it defines `d(p*) = D′(p*)`); this shrinks the class,
  so the nonidentification statement is stronger; the paper's construction is stationary and
  satisfies it. -/
theorem theorem_3 (V pstar q Γ d0 ρ ϵ0 H : ℝ) (hp : 0 < pstar ∧ pstar < V)
    (hq : 0 < q ∧ q < 1) (hΓ1 : Γ < 1) (hd0 : 0 < d0) (hρ : 0 < ρ) (hϵ0 : 0 < ϵ0)
    (hΓ0 : 0 < Γ) (hH : 1 ≤ H) (hϵ0small : ϵ0 < min pstar (V - pstar))
    (est : ℝ → ℝ → (T : ℕ) → (Fin T → ℝ) → (Fin T → ℝ) → (Fin T → ℝ) → ℝ) :
    ¬ AsympUnbiased (twoQ q) (InClass (twoS pstar) (twoQ q) V Γ d0 ρ ϵ0 H pstar)
        (fun P ϵ δ T ι => est ϵ δ T (fun j => twoS pstar ϵ (ι j))
          (fun j => totalSales (twoS pstar ϵ) (twoQ q) δ P ι (j + 1))
          (fun j => sameDaySales (twoS pstar ϵ) (twoQ q) δ P ι (j + 1)))
        (fun P => demandGradient P pstar) := by sorry

end SwitchbackFLD
