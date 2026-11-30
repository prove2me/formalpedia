-- Prove2me | solution 1 for Nikodym.LowerBound.degreeFacts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:09:19.213114+00:00
-- url     : https://prove2.me/submissions/f9f171a4-f33d-427d-a7c4-5e7db1e745eb

import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
import Definitions.hex_60.hex_49.Def_Nikodym_LowerBound_Algebra_Assembly
import Theorems.hex_b7.hex_a3.Thm_Nikodym_LowerBound_natDegree_affineHilbertPoly_of_infinite
import Theorems.hex_91.hex_aa.Thm_Nikodym_LowerBound_leadingCoeff_affineHilbertPoly_of_infinite
import Theorems.hex_b4.hex_8c.Thm_Nikodym_LowerBound_degree_pos_of_infinite

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {d : ℕ}
variable [Infinite K]
variable (K d)
namespace Nikodym.LowerBound
theorem _root_.solution : DegreeFacts K d where
  natDegree_affineHilbertPoly I hI := by
    haveI := hI
    exact natDegree_affineHilbertPoly_of_infinite I
  leadingCoeff_affineHilbertPoly I hI := by
    haveI := hI
    exact leadingCoeff_affineHilbertPoly_of_infinite I
  degree_pos I hI := by
    haveI := hI
    exact degree_pos_of_infinite I
end Nikodym.LowerBound
