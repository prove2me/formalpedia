-- Prove2me | Theorems.hex_2a.hex_9a.Thm_EPRPhase_claim_2
-- name    : EPRPhase.claim_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:53.446286+00:00
-- url     : https://prove2.me/theorems/2a9a2773-68f0-54ff-931b-0f441d0bb7e1
-- title:
--   Claim 2 — $\mathrm{Toy}(s)$ reduces to $\mathrm{Toy}(0)$ (EPR) for $s<0$
-- statement:
--   Claim 2. For every real (polynomial-time computable) $s<0$, $\mathrm{Toy}(s)$ is reducible to $\mathrm{Toy}(0)$, the EPR problem: for every exponent $c$ there are $c'$ and a polynomial-time many-one reduction from $\mathrm{Toy}(s)$ at $c$ to $\mathrm{Toy}(0)$ at $c'$.
--
--   Differences from the source:
--   - reading: fixed real coefficients (input format unspecified) → coefficients assumed polynomial-time computable (RealPolyTime); excluded cases: non-computable reals; reason: the reductions and verifiers compute with them (p. 11 "Since K does not depend on n"); every rational or algebraic coefficient is covered
--   - encoding: H = Σ w_ℓ H_ℓ with 0 < w_ℓ ≤ poly(n), thresholds with b − a ≥ 1/poly(n) → instances (n, list of (term, ordered tuple of distinct qubits, rational weight), rational thresholds), weights in (0,(n+1)^c], codes of ≤ (n+1)^c bits, pairwise distinct (term, tuple) pairs, b − a ≥ (n+1)^{−c}, ground energy = least eigenvalue; reason: input encoding of the Local Hamiltonian problem; repeated terms on one tuple merge into one weight
--   - reading: Toy(s): positive edge weights (no bound stated on p. 2) → weights 0 < w ≤ (n+1)^c as in Definition 1; reason: Definition 1 is the paper's convention for every S⁺ problem
--   - reading: "reducible" between problems with polynomial bounds → for every exponent c some exponent c′ and a reduction from the problem at c to the problem at c′; reason: the paper never fixes the polynomials
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Claim 2 (Section 1.1.1, toy model), p. 2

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

/-- Claim 2 (arXiv:2604.13026v1, Claim 2, §1.1.1, p. 2). For `s < 0`, `Toy(s)` is reducible to
`Toy(0)`, also known as the EPR problem [Kin23]. ("By reducible we mean there exists a polynomial-time
reduction.")

**Formalization Note** `Toy(s)` is the `{J(s)}⁺`-Hamiltonian problem with
`J(s) = −s|ψ−⟩⟨ψ−| − |ψ+⟩⟨ψ+|` (`toyTerm s`).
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
theorem claim_2 (s : ℝ) (hs0 : s < 0) (hs : RealPolyTime s) :
    ReducesTo [twoLocal (toyTerm s)] [twoLocal (toyTerm 0)] := by sorry

end EPRPhase
