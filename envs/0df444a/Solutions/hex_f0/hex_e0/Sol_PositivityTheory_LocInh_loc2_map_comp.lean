-- Prove2me | solution 1 for PositivityTheory.LocInh.loc2_map_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:20.9275+00:00
-- url     : https://prove2.me/submissions/83acbc7c-9cca-4754-9790-d01c76cca649

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Theorems.hex_a7.hex_36.Thm_P2M_Formalism_Per6_Loc2_map_mk__be6840e1db8c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {A : Type} [CommRing A] {a t : A}
namespace PositivityTheory.LocInh
theorem _root_.solution (f : A →+* A) (ha : f a = a) (c : A) (hc : IsUnit (Per6.Loc2.mk₀ a t c))
    (ht : f t = c * t) :
    (Per6.Loc2.map f ha c hc ht).comp (Per6.Loc2.mk₀ a t) = (Per6.Loc2.mk₀ a t).comp f :=
  RingHom.ext (Per6.Loc2.map_mk₀ f ha c hc ht)
end PositivityTheory.LocInh
