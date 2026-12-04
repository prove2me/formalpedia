-- Prove2me | solution 1 for GlobalTheory.LocOver.UnipOnto.z_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:06:43.795534+00:00
-- url     : https://prove2.me/submissions/22d76392-f7bd-4317-9172-1f76c8f555a9

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
import Theorems.hex_30.hex_61.Thm_GlobalTheory_LocOver_UnipOnto_pairing_isotropicSpan_lastVector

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
variable {H} {r : ℕ} (Fr : FrameD H r)
namespace GlobalTheory.LocOver.UnipOnto
theorem _root_.solution : ∀ w ∈ H.X Fr.f, H.h (Fr.f (Fin.last r)) w = 0 := by
  intro w hw; rw [h_right, pairing_isotropicSpan_lastVector Fr w hw, map_zero]
end GlobalTheory.LocOver.UnipOnto
