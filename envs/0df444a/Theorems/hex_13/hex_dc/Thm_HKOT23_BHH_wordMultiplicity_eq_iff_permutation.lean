-- Prove2me | Theorems.hex_13.hex_dc.Thm_HKOT23_BHH_wordMultiplicity_eq_iff_permutation
-- name    : HKOT23.BHH.wordMultiplicity_eq_iff_permutation
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:33:37.400797+00:00
-- url     : https://prove2.me/theorems/13dc070e-edae-5ac3-87b8-fc5055ee5d9d
-- title:
--   Words have equal multiplicities exactly when they differ by a permutation
-- statement:
--   Let $K$ be a type with decidable equality, let $r\in\mathbb N$, and let $w,v:\{0,\ldots,r-1\}\to K$ be words. Write $m_w(a)$ for the number of occurrences of $a\in K$ in $w$. Then
--   $$m_w=m_v\quad\Longleftrightarrow\quad\exists\pi\in S_r,\ v\circ\pi=w.$$
--
--   This identifies permutation orbits of words with their multiplicity data in the symmetric tensor proof.
-- source:
--   Local Lean source: `Solutions/HKOT23SymmetricTensorSpan.lean`, lines 47–69 (module `Solutions.HKOT23SymmetricTensorSpan`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_1f.hex_a0.Def_HKOT23Verified_HKOT23SymmetricTensorSpan
import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.wordMultiplicity_eq_iff_permutation {K : Type*} [DecidableEq K] {r : ℕ}
    (w v : Fin r → K) :
    HKOT23.BHH.wordMultiplicity w=HKOT23.BHH.wordMultiplicity v ↔
      ∃ π : Equiv.Perm (Fin r),v ∘ π=w := by sorry
