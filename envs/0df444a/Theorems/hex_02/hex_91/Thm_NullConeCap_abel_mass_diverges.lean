-- Prove2me | Theorems.hex_02.hex_91.Thm_NullConeCap_abel_mass_diverges
-- name    : NullConeCap.abel_mass_diverges
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:19:43.3711+00:00
-- url     : https://prove2.me/theorems/02914c97-11be-5339-87b9-ee67bf413ea6
-- title:
--   Abel-damped reflected mass diverges under a positive weight floor
-- statement:
--   Let $w_n$ be real weights with $0<m\leq w_n\leq1$ for every $n$. The Abel-damped reflected mass satisfies
--
--   $$
--   \sum_{n\geq0}q^n w_n\longrightarrow+\infty\qquad(q\uparrow1).
--   $$
--
--   The series gives the reflected-mass obstruction when damping is removed from a family with a common positive spectral floor.
-- source:
--   Original Prove2Me Abel-damping model motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Eq. (5.23), https://arxiv.org/html/2611.34924v1#S5.E23.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
open Filter
open scoped Topology

theorem NullConeCap.abel_mass_diverges {w : ℕ → ℝ} {m : ℝ} (hm : 0 < m)
    (floor : ∀ n, m ≤ w n) (upper : ∀ n, w n ≤ 1) :
    Tendsto (fun q : ℝ => ∑' n, q ^ n * w n) (𝓝[<] (1 : ℝ)) atTop := by sorry
