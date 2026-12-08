-- Prove2me | Theorems.hex_0b.hex_ac.Thm_EPRPhase_theorem_5
-- name    : EPRPhase.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:54.485017+00:00
-- url     : https://prove2.me/theorems/0bac5a09-22ff-577f-8972-a9be01e25db5
-- title:
--   Theorem 5 — assuming Conjecture 2, the complete classification of the $\{K\}^+$-Hamiltonian problem
-- statement:
--   Theorem 5. Assume Conjecture 2: the EPR* problem is in BPP (for every polynomial-time computable $b\in[-1,1]$, the $\{K^b_{\mathrm{EPR}}\}^+$ problem is in BPP). For real (polynomial-time computable) $\alpha\ge\beta\ge\gamma$ and $K$ as in Eq. (1), the $\{K\}^+$-Hamiltonian problem is: 1. QMA-complete if $\alpha\ge\beta\ge\gamma>0$; 2. NP-complete if $\alpha=\beta>0=\gamma$; 3. StoqMA-complete if $\alpha>\beta>0=\gamma$ or $\alpha\ge\beta>0>\gamma$; 4. else (none of the conditions of 1–3 holds), in BPP.
--
--   Differences from the source:
--   - reading: "StoqMA-hard" / "X-complete" / "in BPP" for a problem whose weights are ≤ poly(n) and promise gap ≥ 1/poly(n) → X-hard at some polynomial exponent c of KPlus S c and in X at every exponent c (in promise-BPP at every c); reason: the paper never fixes the polynomial; convention of the published SingleInteraction.sihProblem
--   - reading: fixed real coefficients (input format unspecified) → coefficients assumed polynomial-time computable (RealPolyTime); excluded cases: non-computable reals; reason: the reductions and verifiers compute with them (p. 11 "Since K does not depend on n"); every rational or algebraic coefficient is covered
--   - encoding: H = Σ w_ℓ H_ℓ with 0 < w_ℓ ≤ poly(n), thresholds with b − a ≥ 1/poly(n) → instances (n, list of (term, ordered tuple of distinct qubits, rational weight), rational thresholds), weights in (0,(n+1)^c], codes of ≤ (n+1)^c bits, pairwise distinct (term, tuple) pairs, b − a ≥ (n+1)^{−c}, ground energy = least eigenvalue; reason: input encoding of the Local Hamiltonian problem; repeated terms on one tuple merge into one weight
--   - reading: Conjecture 2, "The EPR* problem is in BPP" → hypothesis: for every polynomial-time computable b ∈ [−1, 1], the {K^b_EPR}⁺ problem is in promise-BPP at every exponent; reason: EPR* is the family over b ∈ [−1, 1] (p. 5); the conjecture is a premise, not an axiom
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Theorem 5, p. 5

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

/-- Theorem 5 (arXiv:2604.13026v1, Theorem 5, p. 5). Assuming Conjecture 2, the complexity of the
`{K}⁺`-Hamiltonian problem, where `K` is defined in Eq. (1), depends on real numbers `α ≥ β ≥ γ`:
1. If `α ≥ β ≥ γ > 0`, it is QMA-complete.
2. If `α = β > 0 = γ`, it is NP-complete.
3. If `α > β > 0 = γ` or `α ≥ β > 0 > γ`, it is StoqMA-complete.
4. Else, it is in BPP.

**Formalization Note** Conjecture 2 (p. 5: "The EPR* problem is in BPP") is the hypothesis `hConj2`
(read as: for every polynomial-time computable `b ∈ [−1, 1]`, the `{K^b_EPR}⁺` problem is in BPP), not
an axiom. `K = bellTerm α β γ` (Eq. (1)). Clause 4's "else" is the negation of the conditions of
clauses 1–3.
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
theorem theorem_5
    (hConj2 : ∀ b : ℝ, -1 ≤ b → b ≤ 1 → RealPolyTime b → InBPP [twoLocal (eprStarTerm b)])
    (α β γ : ℝ) (hαβ : β ≤ α) (hβγ : γ ≤ β)
    (hα' : RealPolyTime α) (hβ' : RealPolyTime β) (hγ' : RealPolyTime γ) :
    (0 < γ → QMAComplete [twoLocal (bellTerm α β γ)]) ∧
      (α = β ∧ 0 < β ∧ γ = 0 → NPComplete [twoLocal (bellTerm α β γ)]) ∧
      ((β < α ∧ 0 < β ∧ γ = 0) ∨ (β ≤ α ∧ 0 < β ∧ γ < 0) →
        StoqMAComplete [twoLocal (bellTerm α β γ)]) ∧
      (¬ (0 < γ) → ¬ (α = β ∧ 0 < β ∧ γ = 0) →
        ¬ ((β < α ∧ 0 < β ∧ γ = 0) ∨ (β ≤ α ∧ 0 < β ∧ γ < 0)) →
        InBPP [twoLocal (bellTerm α β γ)]) := by sorry

end EPRPhase
