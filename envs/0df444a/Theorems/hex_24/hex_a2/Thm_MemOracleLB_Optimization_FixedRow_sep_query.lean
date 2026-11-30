-- Prove2me | Theorems.hex_24.hex_a2.Thm_MemOracleLB_Optimization_FixedRow_sep_query
-- name    : MemOracleLB.Optimization.FixedRow.sep_query
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:52:58.27855+00:00
-- url     : https://prove2.me/theorems/24a242d7-1642-5b1b-8989-a9465fc00209
-- title:
--   Separating queries are rare before $c_0 n^2/\log^2 n$ steps (fixed public row)
-- statement:
--   Let $n=m+1$, let $A=(A_1,\dots,A_m)$ have i.i.d. $N(0,\tfrac1n I_n)$ rows, and let $C_0\ge1$. For $L=\ell n$ and $b\in\{1,3\}$ consider the scaled hard bodies
--
--   $$2K_b(A)=\{2x:\ |\langle A_i,x\rangle|\le1\ \forall i,\ |x_n|\le bL\}.$$
--
--   There are constants $\ell>3$, $c_0>0$ and $N\ge2$ (depending only on $C_0$) such that for all $m$ with $m+1\ge N$ and every deterministic adaptive membership-query strategy `act` (a map from answer histories to the next query or an output),
--
--   $$\Pr_A\Bigl[\tau(A)\le \Bigl\lfloor \frac{c_0 n^2}{\log^2 n}\Bigr\rfloor\Bigr]\le \frac18+1024\,\Pr_A\bigl[A\notin\mathcal G_{C_0}\bigr],$$
--
--   where $\tau(A)$ (`firstSep act A L`) is the index of the first query of the run of `act` against the membership oracle of $2K_1(A)$ that lies in $2K_3(A)\setminus 2K_1(A)$, and $\mathcal G_{C_0}$ is the good event `goodSet C₀ m`.
--
--   This is the core of the paper's Lemma 4.3: until a separating query appears, the runs against $2K_1$ and $2K_3$ coincide, and a separating query localizes the normal of the hidden rows, which by the product-partition Lemma 1.5 cannot happen with constant probability after only $c_0n^2/\log^2 n$ queries.
-- source:
--   Vempala, A Nearly Quadratic Lower Bound for Linear Optimization over Convex Bodies in the Membership Oracle Model (STOC 2027 #365), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/365.pdf, Lemma 4.3 and its proof (PDF pp.20-21), deterministic-strategy variant with the last row fixed to e_n

import Mathlib
import Definitions.hex_92.hex_17.Def_MemOracleLB_Optimization_FixedRow

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.FixedRow

theorem sep_query (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∃ ℓ c₀ : ℝ, 3 < ℓ ∧ 0 < c₀ ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ m : ℕ, N ≤ m + 1 → ∀ act : List Bool → Sum (E (m + 1)) ℝ,
      rowLaw m (m + 1) {A | firstSep act A (ℓ * (m + 1)) ≤
        (⌊c₀ * (m + 1 : ℝ) ^ 2 / (Real.log (m + 1)) ^ 2⌋₊ : ℕ∞)} ≤
        1 / 8 + 1024 * rowLaw m (m + 1) (goodSet C₀ m)ᶜ := by sorry

end MemOracleLB.Optimization.FixedRow
