-- Prove2me | solution 1 for Nikodym.LowerBound.gridJetsLinearMap_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:56.518422+00:00
-- url     : https://prove2.me/submissions/ef51522f-4530-4977-8a9f-d6d7729cf52d

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ)
omit [Fintype F]
namespace Nikodym.LowerBound
theorem _root_.solution (f : MvPolynomial (Fin d) K) (x : Fin d → F) :
    gridJetsLinearMap I r (Ideal.Quotient.mk I f) x =
      Ideal.Quotient.mk (jetIdeal I (liftPt x) r) f :=
  rfl
end Nikodym.LowerBound
