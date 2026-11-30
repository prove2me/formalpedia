-- Prove2me | solution 1 for Nikodym.LowerBound.finrank_restrictTotalDegree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:36:42.686499+00:00
-- url     : https://prove2.me/submissions/c0250ffe-2f20-4760-bca2-d400da85709f

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Theorems.hex_85.hex_4e.Thm_Nikodym_LowerBound_card_exponentsLE
import Theorems.hex_92.hex_0c.Thm_Nikodym_LowerBound_restrictTotalDegree_eq_restrictSupport

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (t : ℕ) :
    Module.finrank K (restrictTotalDegree (Fin d) K t) = (t + d).choose d := by
  rw [restrictTotalDegree_eq_restrictSupport,
    Module.finrank_eq_nat_card_basis (basisRestrictSupport K _), Nat.card_coe_set_eq,
    Set.ncard_coe_finset, card_exponentsLE]
end Nikodym.LowerBound
