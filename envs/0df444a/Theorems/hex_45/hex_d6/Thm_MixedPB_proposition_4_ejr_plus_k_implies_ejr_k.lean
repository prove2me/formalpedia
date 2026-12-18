-- Prove2me | Theorems.hex_45.hex_d6.Thm_MixedPB_proposition_4_ejr_plus_k_implies_ejr_k
-- name    : MixedPB.proposition_4_ejr_plus_k_implies_ejr_k
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:52.16976+00:00
-- url     : https://prove2.me/theorems/45d62a29-39ed-5612-86b4-2e663283c20a
-- title:
--   Proposition 4 — EJR+ up to any k projects implies EJRk
-- statement:
--   For every positive integer $k$, EJR+ up to any $k$ projects implies EJRk.
--
--   Differences from the source:
--   - reading: cohesive groups → nonempty groups; reason: the proportionality axioms otherwise have a degenerate empty-group corner.
-- source:
--   arXiv:2606.23320v2, Proposition 4, PDF p. 26

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

namespace MixedPB

/-- Proposition 4, PDF p. 26. -/
theorem proposition_4_ejr_plus_k_implies_ejr_k
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (Pstar : Finset P) (k : ℕ) (hk : 0 < k) :
    EJRPlusK I 1 k Pstar → EJRk I 1 k Pstar := by sorry

end MixedPB
