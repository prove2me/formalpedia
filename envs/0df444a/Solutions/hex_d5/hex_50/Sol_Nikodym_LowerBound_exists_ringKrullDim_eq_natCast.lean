-- Prove2me | solution 1 for Nikodym.LowerBound.exists_ringKrullDim_eq_natCast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:42:08.62086+00:00
-- url     : https://prove2.me/submissions/b72c37ab-0503-4dce-ac2a-803169822da5

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Theorems.hex_9f.hex_d8.Thm_Nikodym_LowerBound_exists_mvPolynomial_algHom_injective_isIntegral

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
include K
namespace Nikodym.LowerBound
theorem _root_.solution : ∃ n : ℕ, ringKrullDim A = n := by
  obtain ⟨s, -, -, -, hs⟩ := exists_mvPolynomial_algHom_injective_isIntegral K A
  exact ⟨s, hs⟩
end Nikodym.LowerBound
