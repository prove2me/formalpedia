-- Prove2me | solution 1 for Nikodym.LowerBound.mem_restrictionSpace_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:02:42.274273+00:00
-- url     : https://prove2.me/submissions/0b31585a-1493-46a3-87f4-cf8aa9b6d0ee

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {v : MvPolynomial (Fin d) K ⧸ I} :
    v ∈ restrictionSpace I t ↔
      ∃ f ∈ restrictTotalDegree (Fin d) K t, Ideal.Quotient.mk I f = v :=
  Submodule.mem_map
end Nikodym.LowerBound
