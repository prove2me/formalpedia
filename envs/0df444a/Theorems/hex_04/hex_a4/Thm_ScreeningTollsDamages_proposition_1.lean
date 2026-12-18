-- Prove2me | Theorems.hex_04.hex_a4.Thm_ScreeningTollsDamages_proposition_1
-- name    : ScreeningTollsDamages.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:08.717948+00:00
-- url     : https://prove2.me/theorems/04a49998-01a7-58d9-a7ba-1cb58228b6c4
-- title:
--   Proposition 1 — with a common value for $B$, damages are not optimal and every feasible mechanism is Pareto-dominated by a toll-only one
-- statement:
--   Suppose $0 < s_A < 1$, $s_B \ge 1$, $\gamma \in [0,1]$ and all agents have the same value $b \in (0,1]$ for good $B$: the type distribution is nonatomic on $[0,1] \times \{b\}$. Then the optimal mechanism does not use damages: every optimal mechanism gives quality $1$ to almost every participating type. Moreover any feasible mechanism is weakly Pareto-dominated by a feasible mechanism that uses only tolls, i.e. one with $x(a,b) \equiv 1$: every type's utility and the designer's objective (O) weakly increase.
--
--   Differences from the source:
--   - reading: the optimal mechanism does not use damages → every optimal mechanism gives quality 1 to F-almost every participating type; reason: a damage offered only to an F-null set of types (e.g. the cutoff type a̲, where it is incentive compatible) changes no utility and not the objective, so the claim can only hold up to null sets
--   - encoding: all agents have the same value b > 0 for good B → the type space is [0,1] × {b} with b ∈ (0,1], F nonatomic on it; (IC) and (IR) range over this type space; reason: values lie in [0,1] (p. 6); s_A > 0 is the baseline assumption s_A, s_B > 0
--   - encoding: deterministic direct mechanism (c, x, y) with the integrals (O) and (S) → measurable toll and quality rules and measurable allocation sets {y = A}, {y = B}; the toll in (O) counts for participating types only (κ(∅) = 0); reason: the integrals in (O) and (S) presuppose measurability; Appendix A (p. 35) gives the outside option toll 0; no instance changes
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Proposition 1, p. 9

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism

open MeasureTheory

namespace ScreeningTollsDamages

open Mechanism

/-- **Proposition 1** (arXiv:2508.04456v6, Proposition 1, p. 9). Suppose `s_A < 1`, `s_B ≥ 1`,
and all agents have the same value `b > 0` for good `B` (the type distribution is a nonatomic
distribution on `[0, 1] × {b}`). Then the optimal mechanism does not use damages. Moreover, any
feasible mechanism is weakly Pareto-dominated by a mechanism that uses only tolls, i.e. one with
`x(a, b) ≡ 1`: every type is weakly better off and the designer's objective weakly increases.

**Formalization Note** "The optimal mechanism does not use damages" is stated as: every optimal
mechanism gives quality `1` to `F`-almost every participating type (a damage offered only to a
null set of types, e.g. the cutoff type, changes no utility and not the objective). The objective
is (O) for a given `γ ∈ [0, 1]`; IC and IR range over the type space `[0, 1] × {b}`. -/
theorem proposition_1 (μ : Measure (ℝ × ℝ)) (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    (hμ : IsTypeDist (Set.Icc 0 1 ×ˢ {b}) μ) (sA sB : ℝ) (hsA : 0 < sA) (hsA1 : sA < 1)
    (hsB : 1 ≤ sB) (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (∀ M : Mechanism, IsOptimalIn (fun _ => True) (Set.Icc 0 1 ×ˢ {b}) μ sA sB (fun _ => 1) γ M →
      μ {q | q ∈ Set.Icc 0 1 ×ˢ {b} ∧ M.good q ≠ none ∧ M.qual q ≠ 1} = 0) ∧
    ∀ M : Mechanism, M.Feasible (Set.Icc 0 1 ×ˢ {b}) μ sA sB →
      ∃ M' : Mechanism, M'.Feasible (Set.Icc 0 1 ×ˢ {b}) μ sA sB ∧
        (∀ q ∈ Set.Icc 0 1 ×ˢ {b}, M'.qual q = 1) ∧
        (∀ q ∈ Set.Icc 0 1 ×ˢ {b}, M.util q q ≤ M'.util q q) ∧
        wObjective μ (fun _ => 1) γ M ≤ wObjective μ (fun _ => 1) γ M' := by sorry

end ScreeningTollsDamages
