-- Prove2me | Theorems.hex_02.hex_6b.Thm_EthierKurtz_spin_flip_cylinder_range_dense
-- name    : EthierKurtz.spin_flip_cylinder_range_dense
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:51:12.19336+00:00
-- url     : https://prove2.me/theorems/026bfcf0-8133-47fe-9ef6-8b4978c2ce0f
-- title:
--   Range condition for the spin-flip generator on cylinder functions
-- statement:
--   This is the range condition behind the spin-flip generation theorem of Ethier and Kurtz (Chapter 8, Theorem 3.5).
--
--   Let $S$ be a countable set of sites and $E=\{0,1\}^S$ the compact product space of spin configurations (with `Bool` relabelling the spins $\pm1$). For $i\in S$ let ${}_i\eta$ denote the configuration obtained from $\eta$ by flipping the spin at $i$, and for $f\in C(E)$ let
--   $$\|\Delta_i f\|=\sup_{\eta\in E}\bigl|f({}_i\eta)-f(\eta)\bigr|$$
--   be its variation in the $i$-th coordinate. Let the flip rates $c_i\in C(E)$, $i\in S$, satisfy
--
--   1. $c_i(\eta)\ge 0$ for all $i,\eta$;
--   2. $\sup_i\|c_i\|<\infty$;
--   3. there is $K$ with $\sum_{k\in S}\|\Delta_k c_i\|\le K$ for every $i$ (the series being summable).
--
--   For $f$ with $\sum_i\|\Delta_i f\|<\infty$ write
--   $$\Omega f(\eta)=\sum_{i\in S}c_i(\eta)\bigl(f({}_i\eta)-f(\eta)\bigr).$$
--   Then there is $r>0$ such that the set
--   $$\{\,r f-\Omega f:\ f\in C(E)\text{ depends on only finitely many coordinates}\,\}$$
--   is dense in $C(E)$ in the uniform norm.
--
--   Together with the positive maximum principle for $\Omega$, this is exactly the hypothesis needed to apply the Hille–Yosida-type generation theorem (Ethier–Kurtz Ch. 4, Thm. 2.2) to the cylinder-function part of $\Omega$, and to identify its closure with the closure of $\Omega$ on the full summable-variation domain.
--
--   **Formalization Note** The pairs $(f,\Omega f)$ are taken from the platform definition `spinFlipGraph`, restricted to those $f$ for which some finite set $F\subseteq S$ has the property that agreement on $F$ forces equal values of $f$.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley 1986, https://doi.org/10.1002/9780470316658, Chapter 8, Section 3, proof of Theorem 3.5 (conditions (3.24)-(3.25)), p. 381; range estimate after Liggett, Interacting Particle Systems, Ch. I, Thm 3.9

import Definitions.hex_53.hex_3e.Def_EthierKurtz_spinFlipGraph

open Filter
open scoped Topology BigOperators

namespace EthierKurtz

/-- Range condition for the spin-flip generator on cylinder functions: for some
`r > 0`, the functions `r f - Ω f`, with `f` a continuous function depending on
finitely many coordinates, are dense in `C(S → Bool)`. -/
theorem spin_flip_cylinder_range_dense (S : Type*) [Countable S]
    (c : S → C(S → Bool, ℝ))
    (hnonneg : ∀ i η, 0 ≤ c i η)
    (hrates : ∃ M : ℝ, ∀ i, ‖c i‖ ≤ M)
    (hinfluence : ∃ M : ℝ, ∀ i,
      Summable (spinVariation (c i)) ∧ (∑' j, spinVariation (c i) j) ≤ M) :
    ∃ r : ℝ, 0 < r ∧
      Dense ((fun fg : C(S → Bool, ℝ) × C(S → Bool, ℝ) => r • fg.1 - fg.2) ''
        {fg : C(S → Bool, ℝ) × C(S → Bool, ℝ) |
          fg ∈ spinFlipGraph c ∧ ∃ F : Finset S, ∀ η ξ : S → Bool,
            (∀ i ∈ F, η i = ξ i) → fg.1 η = fg.1 ξ}) := by sorry
