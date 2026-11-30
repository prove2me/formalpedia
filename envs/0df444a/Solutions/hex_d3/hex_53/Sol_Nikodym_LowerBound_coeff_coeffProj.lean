-- Prove2me | solution 1 for Nikodym.LowerBound.coeff_coeffProj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:42:11.44366+00:00
-- url     : https://prove2.me/submissions/92adea3e-043f-4edf-a293-8b9a772e4eb3

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution (π : K' →ₗ[K] K) (g' : MvPolynomial (Fin d) K') (α : Fin d →₀ ℕ) :
    (coeffProj π g').coeff α = π (g'.coeff α) :=
  coeff_sum_monomial_proj π g' α
end Nikodym.LowerBound
