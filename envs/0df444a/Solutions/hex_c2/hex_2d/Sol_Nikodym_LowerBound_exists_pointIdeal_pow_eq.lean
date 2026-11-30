-- Prove2me | solution 1 for Nikodym.LowerBound.exists_pointIdeal_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:42:17.028013+00:00
-- url     : https://prove2.me/submissions/06e59cd2-1c8d-42bf-988b-433e92cfdd15

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Theorems.hex_18.hex_28.Thm_Nikodym_LowerBound_pointIdeal_pow_pairwise_isCoprime

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {ι : Type*} [Finite ι] {x : ι → Fin d → K}
namespace Nikodym.LowerBound
theorem _root_.solution (hx : Function.Injective x) (r : ℕ)
    (w : ∀ i, MvPolynomial (Fin d) K ⧸ pointIdeal (x i) ^ r) :
    ∃ f : MvPolynomial (Fin d) K, ∀ i, Ideal.Quotient.mk (pointIdeal (x i) ^ r) f = w i := by
  obtain ⟨f, hf⟩ := Ideal.pi_quotient_surjective (pointIdeal_pow_pairwise_isCoprime hx r) w
  exact ⟨f, fun i ↦ hf i⟩
end Nikodym.LowerBound
