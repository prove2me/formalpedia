-- Prove2me | solution 1 for UpperTheory.Aff.ratio_both_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:36:29.297936+00:00
-- url     : https://prove2.me/submissions/b926fa42-f323-4a46-9ab5-9cac3f7519b6

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Theorems.hex_e4.hex_78.Thm_UpperTheory_Aff_ratio1_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open UpperTheory UpperTheory.Aff
variable (D : Type) [CommRing D]
variable {D}
variable (D)
namespace UpperTheory.Aff
theorem _root_.solution (d : ℕ) : (ratioBoth D d).Const := by
  intro A _ x y h
  exact Subtype.ext (ratio1_const D d (x := bothToFirst D d |>.app A x) (y := bothToFirst D d |>.app A y) h)
end UpperTheory.Aff
