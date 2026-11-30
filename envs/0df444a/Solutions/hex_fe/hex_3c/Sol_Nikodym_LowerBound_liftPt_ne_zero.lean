-- Prove2me | solution 1 for Nikodym.LowerBound.liftPt_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:52:17.853473+00:00
-- url     : https://prove2.me/submissions/8bf1060a-676c-4ca0-8c4c-53b8d824fb55

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_a5.hex_56.Thm_Nikodym_LowerBound_liftPt_injective
attribute [local simp] Nikodym.LowerBound.liftPt_zero

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Algebra F K]
variable (K)
variable {K}
namespace Nikodym.LowerBound
theorem _root_.solution {v : Fin d → F} (hv : v ≠ 0) : liftPt (K := K) v ≠ 0 := by
  intro h
  exact hv (liftPt_injective K (h.trans (liftPt_zero K).symm))
end Nikodym.LowerBound
