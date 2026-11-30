-- Prove2me | Theorems.hex_1d.hex_89.Thm_FourBlockIP_Prop10_feasible_iff_aggregated
-- name    : FourBlockIP.Prop10.feasible_iff_aggregated
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:57:57.086068+00:00
-- url     : https://prove2.me/theorems/1d8946ff-3186-43ae-9f7b-d763cde02f07
-- title:
--   Aggregating local variables by global coefficient value (Koutecký–Lassota–Ligthart, proof of Proposition 10)
-- statement:
--   Consider a 4-block integer program with global variables $x_0\in\mathbb Z^p$, local variables $x_1,\dots,x_n\in\mathbb Z^t$, global constraints
--
--   $$A_0x_0+\sum_{i=1}^nB_ix_i=b_0 ,$$
--
--   local constraints $C_ix_0+D_ix_i=b_i$ for $i\in[n]$, and bounds $l\le x\le u$. Suppose every entry of every global block $B_i\in\mathbb Z^{r\times t}$ belongs to a set $K=\{k_1,\dots,k_\ell\}\subseteq\mathbb Z$ of $\ell$ distinct values. For a global row $a\in[r]$ and $l\in[\ell]$, define the aggregated variable
--
--   $$z_{al}=\sum_{i=1}^n\ \sum_{j:\,(B_i)_{aj}=k_l}(x_i)_j ,$$
--
--   the sum of the local variables whose coefficient in row $a$ equals $k_l$. Then $x$ is feasible if and only if
--
--   $$\big(A_0x_0\big)_a+\sum_{l=1}^\ell k_l\,z_{al}=(b_0)_a\quad\text{for all }a\in[r],$$
--
--   the local constraints hold, and $l\le x\le u$. The key identity is
--
--   $$\sum_i(B_ix_i)_a=\sum_lk_lz_{al} .$$
--
--   This is the reformulation in the proof of Proposition 10. When the global blocks have few distinct coefficient values, the $r\ell$ variables $z$ capture all interaction between the local blocks and the global constraints. The 4-block IP thereby fits the two-stage framework (Lemma 7) with $r\ell$ additional first-stage variables.
--
--   **Formalization Note** The values $k_l$ are given by an injective map $k:[\ell]\to\mathbb Z$. Feasibility is the platform's `Feasible` predicate for 4-block instances. The aggregated variables are written out explicitly in the statement.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 16, proof of Proposition 10: 'we introduce rℓ variables z ∈ Z^{[r]×[ℓ]} so that z_{il} is the sum of the local variables that have the coefficient k_l in the i-th global row' (matrix E with E_{(i,l),j} = 1 iff B_{ij} = k_l), so that the global constraints read A_0 x_0 + Σ_l k_l z_{·l} = b_0.

import Mathlib
import Definitions.hex_4e.hex_b3.Def_FourBlockIP_FPT_Data

namespace FourBlockIP.Prop10

open FourBlockIP.FPT

theorem feasible_iff_aggregated (I : Instance) {ℓ : ℕ} (k : Fin ℓ → ℤ) (hk : Function.Injective k)
    (hK : ∀ i a j, ∃ l, I.B i a j = k l) (x : Var I → ℤ) :
    Feasible I x ↔
      (∀ a, (∑ j, I.A0 a j * x (.inl j)) + ∑ l, k l * ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin I.t => I.B i a j = k l), x (.inr (i, j)) = I.b0 a) ∧
      (∀ i a, (∑ j, I.C i a j * x (.inl j)) + (∑ j, I.D i a j * x (.inr (i, j))) = I.bi i a) ∧
      (∀ j, I.l j ≤ x j ∧ x j ≤ I.u j) := by sorry

end FourBlockIP.Prop10
