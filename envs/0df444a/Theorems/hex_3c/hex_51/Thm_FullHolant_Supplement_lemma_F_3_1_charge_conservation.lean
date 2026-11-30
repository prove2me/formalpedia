-- Prove2me | Theorems.hex_3c.hex_51.Thm_FullHolant_Supplement_lemma_F_3_1_charge_conservation
-- name    : FullHolant.Supplement.lemma_F_3_1_charge_conservation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:12.963137+00:00
-- url     : https://prove2.me/theorems/3c51c563-e8fb-50af-99db-7232b4977fe0
-- title:
--   §F.3.1 — charge conservation on closed $X$-edge grids; one-sided instances use only central entries
-- statement:
--   Let $q_r(x) = 2\,\mathrm{wt}(x) - r$ be the doubled charge of $x \in \mathbb F_2^r$.
--
--   1. **Charge as a sum of bit charges.** Each bit contributes $+1$ if it is $1$ and $-1$ if it is $0$:
--   $$q_r(x) = \sum_{i=1}^r (2x_i - 1).$$
--   2. **Charge conservation.** Let $\Omega$ be a closed $X$-edge grid with finite edge set $E$ and vertex set $V$. Each edge $e$ has two ends $(e,0), (e,1)$, each attached to a vertex. An assignment gives each end a bit, and the $X$-edge forces opposite bits $x_{(e,1)} = 1 - x_{(e,0)}$. Then the local charges sum to zero:
--   $$\sum_{v \in V} q_{\deg v}(x_v) = \sum_{v \in V} \sum_{h \text{ attached to } v} (2x_h - 1) = 0.$$
--   3. **One-sided instances are central.** If integers $q_v$ ($v \in V$) all have the same weak sign and $\sum_v q_v = 0$, then $q_v = 0$ for every $v$.
--
--   Together, these show that in a closed instance over a common one-sided signature set ($\mathrm{HW}^{\ge}$ or $\mathrm{HW}^{\le}$), every contributing assignment uses only central-layer ($\mathrm{HW}^{=}$) entries. Setting all other entries to zero therefore preserves the Holant value.
--
--   **Formalization Note.** Edge ends are $E \times \mathrm{Bool}$, and attachment to vertices is a function $E \times \mathrm{Bool} \to V$. The local charge at $v$ is the sum over the ends attached to $v$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.3.1 Charge and Hamming layers ('q_r(x) = 2 wt(x) − r ... For a closed X-edge grid Ω with vertex set V(Ω), every edge contributes one 0-bit and one 1-bit. Hence each contributing assignment x ... satisfies Σ_v q_{arity(f_v)}(x_v) = 0 ... In a closed instance over a common one-sided set, all local charges have the same weak sign and sum to zero. Hence every contributing assignment uses only central-layer entries.'), p.F-11 (PDF p.29).

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset

namespace FullHolant.Supplement

theorem lemma_F_3_1_charge_conservation :
    (∀ (r : ℕ) (x : Fin r → Bool),
      2 * ((univ.filter fun i => x i = true).card : ℤ) - r =
        ∑ i, (2 * (if x i then (1 : ℤ) else 0) - 1)) ∧
    (∀ {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
      (endpt : E × Bool → V) (x : E × Bool → Bool),
      (∀ e, x (e, true) = !x (e, false)) →
      ∑ v, ∑ h ∈ univ.filter (fun h => endpt h = v),
        (2 * (if x h then (1 : ℤ) else 0) - 1) = 0) ∧
    (∀ {V : Type} [Fintype V] (q : V → ℤ),
      ((∀ v, 0 ≤ q v) ∨ (∀ v, q v ≤ 0)) → ∑ v, q v = 0 → ∀ v, q v = 0) := by sorry

end FullHolant.Supplement
