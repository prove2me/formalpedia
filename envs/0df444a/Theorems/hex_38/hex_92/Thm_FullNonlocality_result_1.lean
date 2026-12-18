-- Prove2me | Theorems.hex_38.hex_92.Thm_FullNonlocality_result_1
-- name    : FullNonlocality.result_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:15:12.844372+00:00
-- url     : https://prove2.me/theorems/3892e712-e038-5e39-962c-19df997fd110
-- title:
--   Result 1 — non-maximally entangled fully nonlocal states exist in every dimension $d\ge3$
-- statement:
--   For every dimension $d\ge3$ there are Schmidt coefficients $\lambda_0,\dots,\lambda_{d-1}$, all strictly positive (so the state is entangled, of full Schmidt rank) and not all equal to $1/d$ (so it is not maximally entangled), such that the state $\sum_{i=0}^{d-1}\sqrt{\lambda_i}|ii\rangle$ of $\mathbb C^d\otimes\mathbb C^d$ is fully nonlocal.
--
--   Differences from the source:
--   - generalization: "non-maximally entangled states with full nonlocality exist" → the witness has full Schmidt rank (all λ_i > 0) and is not maximally entangled (some λ_i ≠ 1/d); reason: full Schmidt rank implies entangled for d ≥ 2; the paper's witnesses (App. F for d = 3, Eq. (28) for d = 4, Eq. (29) for d ≥ 5) all have it
--   - reading: "states in d × d" (any pure state) → states in Schmidt form ∑ √λ_i |ii⟩; reason: every pure state of ℂ^d ⊗ ℂ^d is a local-unitary image of a Schmidt-form state, and an existence claim is witnessed by one in Schmidt form, as in the proof
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Result 1, p. 6

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt

set_option autoImplicit false

namespace FullNonlocality

/-- Result 1 (arXiv:2604.26605v1, p. 6): non-maximally entangled states with full nonlocality
exist in all dimensions `d ≥ 3`: for every `d ≥ 3` some state `∑_{i<d} √λ_i |ii⟩` with all
`λ_i > 0` (so entangled) and not all `λ_i = 1/d` is fully nonlocal. -/
theorem result_1 (d : ℕ) (hd : 3 ≤ d) :
    ∃ lam : Fin d → ℝ, IsSchmidtCoeffs lam ∧ (∀ i, 0 < lam i) ∧ (∃ i, lam i ≠ 1 / (d : ℝ)) ∧
      IsFullyNonlocalState (pureState (schmidtVec lam)) := by sorry

end FullNonlocality
