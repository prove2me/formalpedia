-- Prove2me | Theorems.hex_00.hex_7e.Thm_NullConeLastCut_fixed_cut_recovery_of_cycle_columns
-- name    : NullConeLastCut.fixed_cut_recovery_of_cycle_columns
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T21:09:17.67226+00:00
-- url     : https://prove2.me/theorems/007e2a81-3e17-5355-baeb-f801b6c0925c
-- title:
--   Eq. (5.38) — Fixed-cut recovery and reflected norm domination
-- statement:
--   For a reflected complete-cycle regulator, let $K_n$ be the finite set of retained cycles at stage $n$. Let $u_{n,c}$ be the doubled-space column for cycle $c$ and $u_c$ its exact open-cap column. Assume distinct stage columns are orthogonal, the masked column $1_{c\in K_n}u_{n,c}$ converges in norm to $u_c$ for each fixed $c$, and the unnormalized reflected one-copy mass is $Z_{1,n}=\sum_{c\in K_n}\|u_{n,c}\|^2$.
--
--   For each nonempty finite union $P$ of complete cycles, show that
--   $$
--   \sum_{c\in P\cap K_n}u_{n,c}\longrightarrow\sum_{c\in P}u_c,
--   \qquad
--   \left\|\sum_{c\in P\cap K_n}u_{n,c}\right\|^2\le Z_{1,n}.
--   $$
--
--   This is the fixed-cut recovery and domination obligation for the signed lower-bound route. Its hypotheses specify the exact columns and the absolute normalization to be obtained from the ordered physical cap.
-- source:
--   Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, §5.2 and Appendix D.2. This is a sufficient-condition reduction for the physical lower-bound question after Eq. (5.38), with explicit interface assumptions. https://arxiv.org/html/2611.34924v1#S5.E38

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
open Filter
open scoped BigOperators Topology

theorem NullConeLastCut.fixed_cut_recovery_of_cycle_columns
    {H Cycle : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq Cycle]
    (kept : ℕ → Finset Cycle) (column : ℕ → Cycle → H) (exactColumn : Cycle → H)
    (Z₁ : ℕ → ℝ)
    (orthogonal : ∀ n c d, c ≠ d → inner ℂ (column n c) (column n d) = 0)
    (recovers : ∀ c, Tendsto (fun n => if c ∈ kept n then column n c else 0)
      atTop (𝓝 (exactColumn c)))
    (mass : ∀ n, (∑ c ∈ kept n, ‖column n c‖ ^ 2) = Z₁ n) :
    (∀ P : Finset Cycle, P.Nonempty →
      Tendsto (fun n => ∑ c ∈ P ∩ kept n, column n c) atTop (𝓝 (∑ c ∈ P, exactColumn c))) ∧
    (∀ (n : ℕ) (P : Finset Cycle), P.Nonempty → ‖∑ c ∈ P ∩ kept n, column n c‖ ^ 2 ≤ Z₁ n) := by sorry
