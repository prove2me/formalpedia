-- Prove2me | Theorems.hex_1c.hex_e6.Thm_KeychainProblem_corollary_1
-- name    : KeychainProblem.corollary_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:55:09.647849+00:00
-- url     : https://prove2.me/theorems/1ce66c46-7900-50c6-891d-f168962d3534
-- title:
--   Corollary 1 — full-upper-triangle permute-equivalence is not in P unless P = NP (corrected: polynomial-time)
-- statement:
--   Assuming $P\neq NP$, no polynomial-time algorithm can determine whether a binary square matrix $A$ is permute-equivalent to a matrix with a full upper triangle. That is, the language of such matrices is not in $P$.
--
--   Differences from the source:
--   - correction: no algorithm can determine whether … → no polynomial-time algorithm can determine whether … (the language is not in P); reason: as printed the claim is false: exhaustive search over all n!² pairs of row and column permutations decides the property (counterexample to the literal claim); the preceding sentence (p. 44: 'it is NP-Hard to determine whether a given matrix is permute equivalent to a matrix with a full upper triangle') gives the intended reading
--   - encoding: assuming P ≠ NP → PneNP := CookPvsNP.P Bool ≠ CookPvsNP.NP Bool (published Turing-machine classes over {0,1}); reason: Lean convention for the standard hypothesis
--   - encoding: binary square matrix → n × n Boolean matrix coded with n in unary; reason: standard code
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Corollary 1, p. 44

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity
import Definitions.hex_26.hex_3e.Def_KeychainProblem_OrderSelection

namespace KeychainProblem

/-- **Corollary 1** (corrected: no polynomial-time algorithm) (Deo-Campo Vuong, Kleinberg,
Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Corollary 1, p. 44). Assuming
`P ≠ NP`, no polynomial-time algorithm can determine whether a binary square matrix `A` is
permute equivalent to a matrix with a full upper triangle: the language of such matrices is not
in `P`.

**Formalization Note.** As printed ("no algorithm can determine") the claim is false: trying all
`n!²` pairs of row and column permutations decides the property. The sentence before it (p. 44:
"it is NP-Hard to determine whether a given matrix is permute equivalent to a matrix with a full
upper triangle") supports the polynomial-time reading. `P` is the published `CookPvsNP.P` over
`{0,1}`; matrices are coded with `n` in unary. -/
theorem corollary_1 (hP : PneNP) : futLang ∉ CookPvsNP.P Bool := by sorry

end KeychainProblem
