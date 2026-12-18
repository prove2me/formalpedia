-- Prove2me | Theorems.hex_25.hex_49.Thm_QMAQCMASpecForr_claim_11_1
-- name    : QMAQCMASpecForr.claim_11_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:22.121975+00:00
-- url     : https://prove2.me/theorems/25494855-2a18-545c-a5ab-411179d8c0f5
-- title:
--   Claim 11.1 (p. 51): ℓ bosons in the 0-momentum mode form the uniform superposition over ℓ-multisets
-- statement:
--   $\frac1{\sqrt{\ell!}}(\tilde a^\dagger_0)^\ell|\mathrm{vac}\rangle$ (81) equals $\sum_S\sqrt{p_S}\,|\mathrm{tt}_S\rangle$ over all multisets $S$ of size $\ell$, $p_S=\frac{\ell!}{2^{n\ell}\prod_x\ell_x!}$ the probability of $S$ when its $\ell$ elements are independent and uniform (82).
--
--   Differences from the source:
--   - encoding: l-boson space with the position Fock basis of (45) and momentum operators defined by (48) → C^{Fock n l} with coordinates the momentum Fock basis, momentum ladder operators acting as in (45), position operators by inverting (48); reason: Section 8.3: the momentum Fock basis is the exact analog of the position one; the Hadamard relation (48) holds in both descriptions, so the operators coincide
--   - encoding: sum over multisets S of size l → sum over l-tuples weighted by prod_x l_x!/l!; reason: a multiset with multiplicities l_x has exactly l!/prod_x l_x! orderings
-- source:
--   arXiv:2511.09551v2, Claim 11.1, p. 51

import Mathlib
import Definitions.hex_af.hex_0b.Def_QMAQCMASpecForr_Boson

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Claim 11.1** (arXiv:2511.09551v2, p. 51). `(1/√ℓ!)(ã†_0)^ℓ|vac⟩` (81) equals the uniform
superposition over multisets of `ℓ` independent uniform elements:
`∑_S √(p_S) |tt_S⟩` with `p_S = ℓ! / (2^{nℓ} ∏_x ℓ_x!)` (82). -/
theorem claim_11_1 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    initS n ℓ = ∑ s : Fin ℓ → Cube n, (msumWeight s : ℂ) •
      ((Real.sqrt ((ℓ.factorial : ℝ) /
          ((2 : ℝ) ^ (n * ℓ) * ∏ x, ((cnt s x).factorial : ℝ))) : ℂ) • ttVec s) := by sorry

end QMAQCMASpecForr
