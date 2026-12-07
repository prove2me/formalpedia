-- Prove2me | Theorems.hex_37.hex_31.Thm_Kyprianou_Ch10_Draft_exercise_10_3_ii_truncated_first_moment_subadditive
-- name    : Kyprianou.Ch10.Draft.exercise_10_3_ii_truncated_first_moment_subadditive
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T07:09:16.266546+00:00
-- url     : https://prove2.me/theorems/3731251e-b2bf-5bc4-a636-68a0b0eac012
-- title:
--   Branching subadditivity of the truncated first moment (Exercise 10.3(ii), Lemma 2, step O1a)
-- statement:
--   Branching subadditivity of the truncated first moment of a continuous-state branching process. Let $Y$ be a continuous-state branching process, $t$ a time, $b$ a mass level, and $x, y$ initial masses. Write $F(t, y) = E_y[Y_t 1\{Y_t \le b\}]$ for the truncated first moment of the mass at time $t$ started from $y$. Then $F(t, x+y) \le F(t, x) + F(t, y)$. The branching law says the mass from $x+y$ is distributed as the sum of two independent copies started from $x$ and $y$, and pointwise $(u+v) 1\{u+v \le b\} \le u 1\{u \le b\} + v 1\{v \le b\}$; integrating over the product law gives the inequality. The pairwise form iterates: in particular $F(t, 1+z) \le F(t, 1) + F(t, z)$, and iterating $n = \lfloor y \rfloor_+$ times bounds $F(t, y)$ for $y > 1$ by a multiple of $F(t, 1)$ plus $F(t, y - n)$. This is the branching-plumbing step (O1a) of the uniform-escape lemma for the size-biased transition kernel in Exercise 10.3(ii) of Kyprianou (2006); together with the extinction-probability monotonicity it gives uniformity of the escape over initial masses $y \ge \delta > 0$ without any affine extinction law.\n\n**Formalization Note** Lean writes time as $\mathbb{R}_{\ge 0}$ and mass as $\mathbb{R}_{\ge 0}^{\infty}$; the truncated first moment is the Lebesgue integral of $m \mapsto \mathrm{ofReal}(m.\mathrm{toReal})$ over $[0, b]$ against the transition law `transition Y t y`.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.3, part ii (original physical PDF pages [300, 301]; Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf); step (1) of the proof architecture in ex103-partii-lemmas/lemma2/solution_draft.lean, the branching subadditivity used in the O2 assembly of Missing Lemma 2 (uniform escape of tilted transitions).

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Draft.exercise_10_3_ii_truncated_first_moment_subadditive :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (t : Time) (b : Mass) (x y : Time),
  HasBranching Y →
  (∫⁻ w in Set.Iic b, ENNReal.ofReal w.toReal ∂ transition Y t (x + y))
    ≤ (∫⁻ w in Set.Iic b, ENNReal.ofReal w.toReal ∂ transition Y t x)
      + (∫⁻ w in Set.Iic b, ENNReal.ofReal w.toReal ∂ transition Y t y) := by sorry
