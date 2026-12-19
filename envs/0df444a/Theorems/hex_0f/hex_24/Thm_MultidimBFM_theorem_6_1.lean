-- Prove2me | Theorems.hex_0f.hex_24.Thm_MultidimBFM_theorem_6_1
-- name    : MultidimBFM.theorem_6_1
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:27:28.841654+00:00
-- url     : https://prove2.me/theorems/0f2437c3-fe52-54ec-ad01-2fe820fbdb80
-- title:
--   Theorem 6.1 — Submod-UniBF is universally BF with value ≥ OPT_Bench/48 − max_i v(G_i)/4 (corrected: λ = 1/3; ∅ at V₁ = 0)
-- statement:
--   For a monotone submodular valuation $v\ge0$, monotone normalized cost classes (no no-overbidding), $B>0$ and any demand answers, Mechanism Submod-UniBF with $\lambda=1/3$ (and its own payments) is universally budget feasible and obtains expected value at least
--   $$\frac{\mathrm{OPT}_{Bench}(v,B,c)}{48}-\frac{\max_{i\in[k]}v(G_i)}{4}\qquad\text{on every }c\in C.$$
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: private cost c_i : 2^{G_i} → ℝ₊, monotone and normalized, from a public class C_i → c_i : Finset (Fin n) → ℝ with c_i(S) = c_i(S ∩ G_i), c_i(∅) = 0, monotone (IsCostFn / IsCostClass); reason: bijection with the paper’s cost functions on 2^{G_i}; nonnegativity follows from normalization and monotonicity
--   - encoding: budget B (the algorithm divides by B) → 0 < B; reason: nondegeneracy: κ = λV₁/B is undefined at B = 0, and a negative budget admits no outcome
--   - reading: argmax / argmin steps (ties unspecified) → every selection rule meeting the argmax / argmin specification, quantified universally; reason: a mechanism is a fixed function of the reports; the claim has to hold whichever optimizer the oracle returns
--   - correction: Taking λ = 0.5 → λ = 1/3; reason: the proof plugs in λ = 1/3 (p. 32, PDF 33: "plugging in λ = 1/3, … v(T) ≥ V₁/3 − max v(G_i)") to get OPT_Bench/48; with λ = 1/2 the same argument gives only OPT_Bench/64 − max_i v(G_i)/4 (DISPROOF.md)
--   - reading: "obtains expected value OPT_Bench/48 − max v(G_i)/4"; the proof’s max_{i∈N₂} v(G₂) → expected value at least OPT_Bench/48 − max_{i∈[k]} v(G_i)/4; reason: a guarantee is a lower bound; v(G₂) is a typo for v(G_i), and the statement maximizes over [k]
--   - correction: payment (B/(λV₁)) v(demd_i | T_i) for every V₁ → output ∅ and no payments when V₁ = LP*₁ = 0; reason: the payment divides by V₁, and κ = 0 ignores costs; the value bound is only proved on the event V₁ ≥ OPT_Bench/4, which at V₁ = 0 forces OPT_Bench = 0 (DISPROOF.md)
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 6.1, p. 32, PDF 33

import Mathlib
import Definitions.hex_77.hex_78.Def_MultidimBFM_Section6

namespace MultidimBFM

open Finset

/-- **Theorem 6.1** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Theorem 6.1, p. 32, PDF 33; corrected: `λ = 1/3`). Taking `λ = 1/3`
in Mechanism Submod-UniBF, we obtain a universally budget-feasible mechanism that obtains expected
value at least `OPT_Bench(v, B, c)/48 − max_{i ∈ [k]} v(G_i)/4`.

**Formalization Note.** Monotone submodular valuation `v ≥ 0`, monotone normalized cost classes
(no no-overbidding), `B > 0`, any demand-answer rule. The printed `λ = 0.5` is replaced by the
`λ = 1/3` the proof plugs in (p. 32, PDF 33); "obtains expected value X" is read as "at least X";
the proof's `max_{i ∈ N₂} v(G₂)` is the statement's `max_i v(G_i)`. Boundary repair: `∅` without
payments when `V₁ = 0`. Payments are the mechanism's own (step 3). -/
theorem theorem_6_1 {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k)
    (C : Fin k → Set (CostFn n)) (hC : IsCostClass owner C)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hmono : IsMonotone v)
    (hsubm : IsSubmodular v) (B : ℝ) (hB : 0 < B)
    (dsel : Split k → Fin k → Finset (Fin n) → Profile n k → Finset (Fin n))
    (hdsel : IsSubmodDSel owner C v B (1 / 3) dsel) :
    (FinMixMech.mk (fun _ : Split k => 1 / 2 ^ k)
        (submodMech owner v B (1 / 3) dsel)).IsUniversallyBF owner C B ∧
      ∀ c, InClass C c →
        optBench owner v B c / 48 - fmax (univ : Finset (Fin k)) (fun i => v (G owner i)) / 4 ≤
          (FinMixMech.mk (fun _ : Split k => 1 / 2 ^ k)
            (submodMech owner v B (1 / 3) dsel)).expValue v c := by sorry

end MultidimBFM
