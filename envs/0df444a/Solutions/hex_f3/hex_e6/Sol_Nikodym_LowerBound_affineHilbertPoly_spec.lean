-- Prove2me | solution 1 for Nikodym.LowerBound.affineHilbertPoly_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:06:43.83944+00:00
-- url     : https://prove2.me/submissions/d48ab270-48e4-4280-909a-35927bf9bce9

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_b5.hex_a7.Thm_Nikodym_LowerBound_evPoly_spec

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K))
    (h : ∃ p : Polynomial ℚ, ∀ᶠ t : ℕ in atTop, (hilbert I t : ℚ) = p.eval (t : ℚ)) :
    ∀ᶠ t : ℕ in atTop, (hilbert I t : ℚ) = (affineHilbertPoly I).eval (t : ℚ) :=
  evPoly_spec (hilbert I) h
end Nikodym.LowerBound
