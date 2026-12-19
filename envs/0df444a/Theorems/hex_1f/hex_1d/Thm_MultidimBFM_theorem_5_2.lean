-- Prove2me | Theorems.hex_1f.hex_1d.Thm_MultidimBFM_theorem_5_2
-- name    : MultidimBFM.theorem_5_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:27:21.072563+00:00
-- url     : https://prove2.me/theorems/1f1d634c-ede1-5faa-9b68-d678fd1ffe97
-- title:
--   Theorem 5.2 — 2ndOpt is budget feasible and v(Ŝ) ≥ max_{i≠î} opt_i (corrected: no payment for Ŝ = ∅)
-- statement:
--   For every selection rule of step 2, Mechanism 2ndOpt is budget feasible on $C$ (truthful, IR, NPT, total payment $\le B$), and its output satisfies $\hat S\subseteq G_{\hat\imath}$ and
--   $$v(\hat S)\ \ge\ \max_{i\ne\hat\imath}\mathrm{opt}_i=\max\{v(S):S\subseteq G_i\text{ for some }i\ne\hat\imath,\ c(S)\le B\}.$$
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: private cost c_i : 2^{G_i} → ℝ₊, monotone and normalized, from a public class C_i → c_i : Finset (Fin n) → ℝ with c_i(S) = c_i(S ∩ G_i), c_i(∅) = 0, monotone (IsCostFn / IsCostClass); reason: bijection with the paper’s cost functions on 2^{G_i}; nonnegativity follows from normalization and monotonicity
--   - encoding: budget B → 0 ≤ B; reason: nondegeneracy: for B < 0 no set is affordable and the maxima defining opt_i / OPT_Alg range over an empty family
--   - reading: argmax / argmin steps (ties unspecified) → every selection rule meeting the argmax / argmin specification, quantified universally; reason: a mechanism is a fixed function of the reports; the claim has to hold whichever optimizer the oracle returns
--   - correction: Mechanism 2ndOpt pays B to î also when Ŝ = ∅ → Ŝ = ∅ is chosen whenever ∅ ∈ ⋃_i S_i, and then nothing is paid; reason: for v ≡ 0, ∅ ∈ S_k is a minimum-cost set and the printed payment B violates no positive transfers; the repaired rule is truthful, IR, NPT and coincides with the printed one when ∅ ∉ ⋃_i S_i (DISPROOF.md)
--   - encoding: v(Ŝ) ≥ max_{i≠î} opt_i = max{…} → v(Ŝ) ≥ opt_i for every i ≠ î, and v(Ŝ) ≥ v(S) for every S ⊆ G_i, i ≠ î, c(S) ≤ B; reason: equivalent pointwise forms of the two printed maxima (k = 1: both are empty)
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 5.2, p. 24, PDF 25

import Mathlib
import Definitions.hex_a2.hex_fb.Def_MultidimBFM_SecondOpt

namespace MultidimBFM

/-- **Theorem 5.2** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Theorem 5.2, p. 24, PDF 25; corrected: no payment for `Ŝ = ∅`).
Mechanism 2ndOpt is budget-feasible, and its output `Ŝ ⊆ G_î` satisfies
`v(Ŝ) ≥ max_{i ≠ î} opt_i = max {v(S) : S ⊆ G_i for some i ≠ î, c(S) ≤ B}`.

**Formalization Note.** For every selection rule of step 2 (ties open), with the NPT boundary
repair of `secondOpt` (output `∅` without payment when `∅ ∈ ⋃_i S_i`; the printed mechanism
pays `B` for `∅` when `v ≡ 0`, violating NPT, see DISPROOF.md). The maximum over `i ≠ î` is
stated pointwise (`∀ i ≠ î`), in both printed forms. -/
theorem theorem_5_2 {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (B : ℝ)
    (hB : 0 ≤ B) (sel : Profile n k → Fin k × Finset (Fin n))
    (hsel : IsSecondOptSel owner C v B sel) :
    (secondOpt B sel).IsBF owner C B ∧
      ∀ c, InClass C c → (sel c).2 ⊆ G owner (sel c).1 ∧
        (∀ i, i ≠ (sel c).1 → optI owner v B c i ≤ v (sel c).2) ∧
        (∀ i, i ≠ (sel c).1 → ∀ S, S ⊆ G owner i → totalCost owner c S ≤ B → v S ≤ v (sel c).2) := by sorry

end MultidimBFM
