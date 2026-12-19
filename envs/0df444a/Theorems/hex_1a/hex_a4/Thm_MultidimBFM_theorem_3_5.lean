-- Prove2me | Theorems.hex_1a.hex_a4.Thm_MultidimBFM_theorem_3_5
-- name    : MultidimBFM.theorem_3_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:23:42.083625+00:00
-- url     : https://prove2.me/theorems/1aa4856f-f4a1-55e9-9789-f4176c0b60c8
-- title:
--   Theorem 3.5 — deterministic truthful mechanisms cannot beat the golden ratio w.r.t. OPT_Alg
-- statement:
--   There are an instance with an additive valuation $v$, additive cost functions and a budget $B>0$ such that every deterministic truthful mechanism whose output is always within budget ($c(f(c))\le B$) — not necessarily IR or budget feasible — obtains value at most $\mathrm{OPT}_{Alg}(v,B,c)/\varphi$, $\varphi=\frac{1+\sqrt5}2$, on some additive cost profile $c$ with $\mathrm{OPT}_{Alg}(v,B,c)>0$.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: additive cost functions (valid inputs, no no-overbidding) → the mechanism is budget feasible on C = all additive cost functions of each player (additiveCostClass); reason: the proof uses exactly these inputs
--   - reading: "M obtains value at most OPT_Alg(v, B, c)/α for some … c" → additionally 0 < OPT_Alg(v, B, c) at that c; reason: a ratio lower bound: with v ≡ 0 the printed sentence would hold for every mechanism; the proof’s bad inputs have positive optimum
--   - reading: "cannot achieve approximation ratio strictly larger than φ" for a truthful (not necessarily budget-feasible) mechanism → every truthful mechanism with c(f(c)) ≤ B on all inputs has an input with value ≤ OPT_Alg/φ; reason: an approximation of the constrained optimum OPT_Alg outputs feasible sets (the proof: "it must return e₂ on input c₁"); "larger" means better here, as the proof shows
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 3.5, p. 15, PDF 16

import Mathlib
import Definitions.hex_cb.hex_6a.Def_MultidimBFM_Mechanism

namespace MultidimBFM

/-- **Theorem 3.5** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Theorem 3.5, p. 15, PDF 16). No deterministic truthful mechanism can
achieve approximation ratio strictly better than `φ = (1 + √5)/2` with respect to `OPT_Alg`, even
with additive valuations and additive cost functions.

**Formalization Note.** There is an instance (additive `v`, `B > 0`, the class of all additive
costs) such that every deterministic truthful mechanism whose output is always within budget
(`c(f(c)) ≤ B`; it approximates the constrained optimum `OPT_Alg`; not necessarily IR or budget
feasible) has an input with `OPT_Alg(c) > 0` and `v(f(c)) ≤ OPT_Alg(c)/φ`. -/
theorem theorem_3_5 :
    ∃ (n k : ℕ) (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ),
      IsValuation v ∧ IsAdditive v ∧ ∃ B : ℝ, 0 < B ∧
        ∀ M : DetMech n k, M.IsTruthful owner (additiveCostClass owner) →
          (∀ c, InClass (additiveCostClass owner) c → totalCost owner c (M.alloc c) ≤ B) →
          ∃ c, InClass (additiveCostClass owner) c ∧ 0 < optAlg owner v B c ∧
            v (M.alloc c) ≤ optAlg owner v B c / ((1 + Real.sqrt 5) / 2) := by sorry

end MultidimBFM
