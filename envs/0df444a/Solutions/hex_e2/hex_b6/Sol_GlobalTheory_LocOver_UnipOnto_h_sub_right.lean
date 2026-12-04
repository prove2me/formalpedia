-- Prove2me | solution 1 for GlobalTheory.LocOver.UnipOnto.h_sub_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:49:57.971152+00:00
-- url     : https://prove2.me/submissions/1b373048-5a53-4567-9e62-6ff587a213d4

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.UnipOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
namespace GlobalTheory.LocOver.UnipOnto
theorem _root_.solution (x y y' : V) : H.h x (y - y') = H.h x y - H.h x y' := by
  rw [h_right H x, h_sub_left, map_sub, ← h_right, ← h_right]
end GlobalTheory.LocOver.UnipOnto
