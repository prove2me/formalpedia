-- Prove2me | Theorems.hex_40.hex_fe.Thm_EPRPhase_claim_1
-- name    : EPRPhase.claim_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:24:19.895486+00:00
-- url     : https://prove2.me/theorems/40fee0a2-4105-5088-a776-635dc45d75f7
-- title:
--   Claim 1 — $\mathrm{Toy}(s)$ is StoqMA-complete for $0<s<1$
-- statement:
--   Claim 1. For every real (polynomial-time computable) $s$ with $0<s<1$, $\mathrm{Toy}(s)$ — the $\{J(s)\}^+$-Hamiltonian problem, $J(s)=-s|\psi^-\rangle\langle\psi^-|-|\psi^+\rangle\langle\psi^+|$, with positive weights bounded by $\mathrm{poly}(n)$ — is StoqMA-complete: StoqMA-hard at some polynomial exponent and in StoqMA at every exponent.
--
--   Differences from the source:
--   - reading: "StoqMA-hard" / "X-complete" / "in BPP" for a problem whose weights are ≤ poly(n) and promise gap ≥ 1/poly(n) → X-hard at some polynomial exponent c of KPlus S c and in X at every exponent c (in promise-BPP at every c); reason: the paper never fixes the polynomial; convention of the published SingleInteraction.sihProblem
--   - reading: fixed real coefficients (input format unspecified) → coefficients assumed polynomial-time computable (RealPolyTime); excluded cases: non-computable reals; reason: the reductions and verifiers compute with them (p. 11 "Since K does not depend on n"); every rational or algebraic coefficient is covered
--   - encoding: H = Σ w_ℓ H_ℓ with 0 < w_ℓ ≤ poly(n), thresholds with b − a ≥ 1/poly(n) → instances (n, list of (term, ordered tuple of distinct qubits, rational weight), rational thresholds), weights in (0,(n+1)^c], codes of ≤ (n+1)^c bits, pairwise distinct (term, tuple) pairs, b − a ≥ (n+1)^{−c}, ground energy = least eigenvalue; reason: input encoding of the Local Hamiltonian problem; repeated terms on one tuple merge into one weight
--   - reading: Toy(s): positive edge weights (no bound stated on p. 2) → weights 0 < w ≤ (n+1)^c as in Definition 1; reason: Definition 1 is the paper's convention for every S⁺ problem, and Toy(s) is the {J(s)}⁺ problem
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Claim 1 (Section 1.1.1, toy model), p. 2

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

/-- Claim 1 (arXiv:2604.13026v1, Claim 1, §1.1.1, p. 2). For `0 < s < 1`, `Toy(s)` is
StoqMA-complete.

**Formalization Note** `Toy(s)` is the `{J(s)}⁺`-Hamiltonian problem with
`J(s) = −s|ψ−⟩⟨ψ−| − |ψ+⟩⟨ψ+|` (`toyTerm s`), positive edge weights bounded by Definition 1's
`poly(n)`.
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
theorem claim_1 (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hs : RealPolyTime s) :
    StoqMAComplete [twoLocal (toyTerm s)] := by sorry

end EPRPhase
