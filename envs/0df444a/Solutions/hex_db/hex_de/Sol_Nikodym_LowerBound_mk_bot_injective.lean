-- Prove2me | solution 1 for Nikodym.LowerBound.mk_bot_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:03:26.7399+00:00
-- url     : https://prove2.me/submissions/8585cc73-1d8a-4089-8c3a-983de2c58950

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution :
    Function.Injective (Ideal.Quotient.mkₐ K (⊥ : Ideal (MvPolynomial (Fin d) K))).toLinearMap := by
  intro f g hfg
  simpa only [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, Ideal.mem_bot,
    sub_eq_zero] using hfg
end Nikodym.LowerBound
