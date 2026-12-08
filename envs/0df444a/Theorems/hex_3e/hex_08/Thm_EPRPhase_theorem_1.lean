-- Prove2me | Theorems.hex_3e.hex_08.Thm_EPRPhase_theorem_1
-- name    : EPRPhase.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:24:33.312533+00:00
-- url     : https://prove2.me/theorems/3e084ad5-9f05-599a-9edd-2e99815a7269
-- title:
--   Theorem 1 — assuming Conjecture 1, the phase diagram of $\mathrm{Toy}(s)$: BPP, StoqMA-, NP-, QMA-complete
-- statement:
--   Theorem 1. Assume Conjecture 1: $\mathrm{Toy}(0)$ (the EPR problem) is in BPP. Then: for $s\le0$, $\mathrm{Toy}(s)$ is in BPP; for $0<s<1$, $\mathrm{Toy}(s)$ is StoqMA-complete; at $s=1$, $\mathrm{Toy}(s)$ is NP-complete; for $s>1$, $\mathrm{Toy}(s)$ is QMA-complete ($s$ polynomial-time computable throughout).
--
--   Differences from the source:
--   - reading: "StoqMA-hard" / "X-complete" / "in BPP" for a problem whose weights are ≤ poly(n) and promise gap ≥ 1/poly(n) → X-hard at some polynomial exponent c of KPlus S c and in X at every exponent c (in promise-BPP at every c); reason: the paper never fixes the polynomial; convention of the published SingleInteraction.sihProblem
--   - reading: fixed real coefficients (input format unspecified) → coefficients assumed polynomial-time computable (RealPolyTime); excluded cases: non-computable reals; reason: the reductions and verifiers compute with them (p. 11 "Since K does not depend on n"); every rational or algebraic coefficient is covered
--   - encoding: H = Σ w_ℓ H_ℓ with 0 < w_ℓ ≤ poly(n), thresholds with b − a ≥ 1/poly(n) → instances (n, list of (term, ordered tuple of distinct qubits, rational weight), rational thresholds), weights in (0,(n+1)^c], codes of ≤ (n+1)^c bits, pairwise distinct (term, tuple) pairs, b − a ≥ (n+1)^{−c}, ground energy = least eigenvalue; reason: input encoding of the Local Hamiltonian problem; repeated terms on one tuple merge into one weight
--   - reading: Toy(s): positive edge weights (no bound stated on p. 2) → weights 0 < w ≤ (n+1)^c as in Definition 1; reason: Definition 1 is the paper's convention for every S⁺ problem
--   - reading: Conjecture 1, "Toy(0) is in BPP" → hypothesis: Toy(0) is in promise-BPP at every exponent c; reason: Toy(0) is a promise problem; the conjecture is a premise, not an axiom
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Theorem 1, p. 3

import Mathlib
import Definitions.hex_e6.hex_43.Def_ContinuumCoulombHardness
import Definitions.hex_0e.hex_f9.Def_SingleInteraction_Supplement_StoqMA
import Definitions.hex_60.hex_41.Def_SingleInteraction_Supplement_Classes
import Definitions.hex_60.hex_50.Def_SingleInteraction_onCodes
import Definitions.hex_0f.hex_b0.Def_EPRPhase_Pauli
import Definitions.hex_27.hex_e7.Def_EPRPhase_SPlus
import Definitions.hex_75.hex_38.Def_EPRPhase_Complexity

open OAI.ContinuumCoulomb SingleInteraction.Supplement

namespace EPRPhase

/-- Theorem 1 (arXiv:2604.13026v1, Theorem 1, p. 3). Assuming Conjecture 1, the following holds:
* For `s ≤ 0`, `Toy(s)` is in BPP.
* For `0 < s < 1`, `Toy(s)` is StoqMA-complete.
* At `s = 1`, `Toy(s)` is NP-complete.
* For `s > 1`, `Toy(s)` is QMA-complete.

**Formalization Note** Conjecture 1 (p. 3: "Toy(0) (the EPR problem) is in BPP") is the hypothesis
`hConj1`, not an axiom. `Toy(s)` is the `{J(s)}⁺`-Hamiltonian problem, `J(s) = toyTerm s`.
* The `S⁺`-Hamiltonian problem (Definition 1, p. 4, with the promise of §1.1, p. 2) is
  `KPlus S c`: `H = Σ_ℓ w_ℓ H_ℓ` with `H_ℓ ∈ S` on ordered tuples of distinct qubits, rational weights
  `0 < w_ℓ ≤ (n+1)^c`, rational thresholds `a < b` with `b − a ≥ (n+1)^{−c}`; YES iff
  `λ_min(H) ≤ a`, NO iff `λ_min(H) ≥ b`. The polynomials of the paper are the exponent `c`.
* "X-complete" (`StoqMAComplete`, `NPComplete`, `QMAComplete`): X-hard (every problem of X reduces in
  polynomial time) at some exponent `c` and in X at every `c`; "in BPP" (`InBPP`): in promise-BPP at
  every `c`; "reducible" (`ReducesTo S T`): for every `c` some `c'` and a polynomial-time many-one
  reduction from `KPlus S c` to `KPlus T c'`. StoqMA, NP, QMA are the published BBT06 / NP / KSV
  classes on bit strings.
* The real coefficients of the fixed terms are assumed polynomial-time computable (`RealPolyTime`);
  the paper never says how they are given. -/
theorem theorem_1 (hConj1 : InBPP [twoLocal (toyTerm 0)]) :
    (∀ s : ℝ, s ≤ 0 → RealPolyTime s → InBPP [twoLocal (toyTerm s)]) ∧
      (∀ s : ℝ, 0 < s → s < 1 → RealPolyTime s → StoqMAComplete [twoLocal (toyTerm s)]) ∧
      NPComplete [twoLocal (toyTerm 1)] ∧
      (∀ s : ℝ, 1 < s → RealPolyTime s → QMAComplete [twoLocal (toyTerm s)]) := by sorry

end EPRPhase
