-- Prove2me | solution 1 for P2M_Formalism_Per6_Loc2_lift_mk__727f58f5637a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:11:01.214688+00:00
-- url     : https://prove2.me/submissions/7ea0114b-5970-413e-b04a-93224b3677c8

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.Per6
open GroundTheory.PAdicHodge
variable {A : Type} [CommRing A] (a t : A)
variable {a t}
namespace Formalism.Per6
namespace Loc2
theorem _root_.solution {E : Type} [CommRing E] (f : A →+* E) (ha : IsUnit (f a)) (ht : IsUnit (f t))
    (x : A) : Loc2.lift f ha ht (Loc2.mk₀ a t x) = f x :=
  (IsLocalization.lift_eq (M := Submonoid.powers (algebraMap A (Localization.Away a) t))
    (S := Localization.Away (algebraMap A (Localization.Away a) t)) _ _).trans
    (IsLocalization.lift_eq (M := Submonoid.powers a) (S := Localization.Away a) _ x)
end Loc2
end Formalism.Per6
