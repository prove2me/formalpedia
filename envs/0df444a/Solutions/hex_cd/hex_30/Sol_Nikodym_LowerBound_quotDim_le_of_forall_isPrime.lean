-- Prove2me | solution 1 for Nikodym.LowerBound.quotDim_le_of_forall_isPrime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:28:54.259125+00:00
-- url     : https://prove2.me/submissions/8c17c56e-ab91-4b9d-a24b-b4e42bdb2645

import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Theorems.hex_48.hex_04.Thm_Nikodym_LowerBound_ringKrullDim_quotient_le_of_forall_isPrime
import Theorems.hex_c4.hex_33.Thm_Nikodym_LowerBound_coe_quotDim


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial (Fin d) K)} {n : ℕ}
    (h : ∀ p : Ideal (MvPolynomial (Fin d) K), p.IsPrime → J ≤ p → quotDim p ≤ n) (hJ : J ≠ ⊤) :
    quotDim J ≤ n := by
  have h' := ringKrullDim_quotient_le_of_forall_isPrime J n fun p hp hJp ↦ by
    rw [← coe_quotDim p hp.ne_top]
    exact_mod_cast h p hp hJp
  rw [← coe_quotDim J hJ] at h'
  exact_mod_cast h'
end Nikodym.LowerBound
