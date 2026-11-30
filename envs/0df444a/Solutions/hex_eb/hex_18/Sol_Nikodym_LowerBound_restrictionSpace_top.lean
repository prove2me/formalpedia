-- Prove2me | solution 1 for Nikodym.LowerBound.restrictionSpace_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:05.746034+00:00
-- url     : https://prove2.me/submissions/7ae39281-bd8c-4e54-bd93-ecbb72537c7b

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (t : ℕ) :
    restrictionSpace (⊤ : Ideal (MvPolynomial (Fin d) K)) t = ⊥ :=
  haveI : Subsingleton (MvPolynomial (Fin d) K ⧸ (⊤ : Ideal (MvPolynomial (Fin d) K))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  Submodule.eq_bot_of_subsingleton
end Nikodym.LowerBound
