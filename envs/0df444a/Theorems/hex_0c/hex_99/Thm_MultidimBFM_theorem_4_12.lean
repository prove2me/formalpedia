-- Prove2me | Theorems.hex_0c.hex_99.Thm_MultidimBFM_theorem_4_12
-- name    : MultidimBFM.theorem_4_12
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:41.504281+00:00
-- url     : https://prove2.me/theorems/0c99a016-5873-53d2-adce-24a630f9b36b
-- title:
--   Theorem 4.12 — XOS-UniBF (λ = 0.5, p = 0.8, no-overbidding) is universally BF with value ≥ OPT_Bench(5)/80 (corrected: ∅ at V₁ = 0)
-- statement:
--   Under no-overbidding, for a nonnegative XOS valuation, monotone normalized cost classes and $B>0$, Algorithm XOS-UniBF with $\lambda=0.5$ and $p=0.8$ (any $e^*$, any step-3 answer), together with suitable payments, is universally budget feasible and obtains expected value at least $\frac1{80}\mathrm{OPT}_{Bench}(5;v,B,c)$ on every $c\in C$.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: private cost c_i : 2^{G_i} → ℝ₊, monotone and normalized, from a public class C_i → c_i : Finset (Fin n) → ℝ with c_i(S) = c_i(S ∩ G_i), c_i(∅) = 0, monotone (IsCostFn / IsCostClass); reason: bijection with the paper’s cost functions on 2^{G_i}; nonnegativity follows from normalization and monotonicity
--   - encoding: XOS valuation v : 2^U → ℝ₊ (maximum of finitely many additive functions, coefficients of any sign), normalized → CompDesignBFM.IsXOS v together with IsValuation v (v(∅) = 0, v ≥ 0); reason: same class: the published definition is the maximum of a nonempty finite family of real additive clauses and bundles nothing else
--   - encoding: budget B (the algorithm divides by B) → 0 < B; reason: nondegeneracy: κ = λV₁/B is undefined at B = 0, and a negative budget admits no outcome
--   - encoding: e* = argmax_{e ∈ U} v(e) (§4.3) → any estar : Fin n with IsTopItem v estar; reason: ties open; e* exists exactly when U ≠ ∅, and for U = ∅ every mechanism outputs ∅ and the claim is empty
--   - encoding: randomized mechanism (random player split, coin) together with suitable payments → FinMixMech over the finite outcome space with the algorithm’s probabilities and an existentially quantified payment rule for every outcome, a function of the reported profile; reason: the algorithm draws finitely many random bits; universal budget feasibility = every outcome of positive probability is a deterministic budget-feasible mechanism
--   - reading: argmax / argmin steps (ties unspecified) → every selection rule meeting the argmax / argmin specification, quantified universally; reason: a mechanism is a fixed function of the reports; the claim has to hold whichever optimizer the oracle returns
--   - correction: step 3 with price κ = λV₁/B for every V₁ ≥ 0 → step 3 outputs ∅ (no payment) when V₁ = 0; reason: at V₁ = 0 (e.g. N₁ = ∅, probability 2^{-k}) κ = 0: the printed VCG payment (1/κ)(…) is undefined and step 3 ignores costs (an item with v(e) = 0 and c(e) > B may be selected, and no payment is then both IR and within budget); the value analysis only uses v(S*) ≥ λV₁/2 − opt^(2), which ∅ meets at V₁ = 0 (DISPROOF.md)
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 4.12, p. 20, PDF 21

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_c4.hex_b5.Def_MultidimBFM_Section4

namespace MultidimBFM

/-- **Theorem 4.12** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Theorem 4.12, p. 20, PDF 21). Taking `λ = 0.5` and `p = 0.8` in
Algorithm XOS-UniBF, together with suitable payments, we obtain a universally budget-feasible
mechanism that obtains expected value at least `OPT_Bench(5; v, B, c)/80`.

**Formalization Note.** Setting of §4.3: XOS valuation `v ≥ 0`, monotone normalized cost classes
with no-overbidding, `B > 0`, any `e* = argmax_e v(e)`, any step-3 selection rule; step 3 outputs
`∅` when `V₁ = 0` (boundary repair). `OPT_Bench(5)` is `optBenchL … 5`. -/
theorem theorem_4_12 {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k)
    (C : Fin k → Set (CostFn n)) (hC : IsCostClass owner C)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (B : ℝ) (hB : 0 < B) (hNO : NoOverbidding owner C B)
    (estar : Fin n) (hestar : IsTopItem v estar)
    (sel : Split k → Profile n k → Finset (Fin n)) (hsel : IsUniBFSel owner C v B (1 / 2) sel) :
    ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
      (FinMixMech.ofRules (coinProb (4 / 5)) (uniBFAlloc owner v B (1 / 2) sel estar) pay).IsUniversallyBF
          owner C B ∧
      ∀ c, InClass C c →
        optBenchL owner v 5 B c / 80 ≤
          (FinMixMech.ofRules (coinProb (4 / 5)) (uniBFAlloc owner v B (1 / 2) sel estar) pay).expValue v c := by sorry

end MultidimBFM
