-- Prove2me | solution 1 for GlobalTheory.UnipFrame.preserves_form_dual_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:41:17.351563+00:00
-- url     : https://prove2.me/submissions/122aa36c-7007-4346-a5ba-f0462e5140e4

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_1c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryFrameDual
import Theorems.hex_81.hex_11.Thm_GlobalTheory_UnipFrame_n_e
import Theorems.hex_38.hex_2f.Thm_GlobalTheory_UnipFrame_n_es

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
open GlobalTheory GlobalTheory.UnipFrame
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r) (y : Fin r → V)
  (hy1 : ∀ a b, H.h (y a) (Fr.f b) = if b = a.castSucc then 1 else 0)
  (hy2 : ∀ a b, H.h (y a) (y b) = 0)
include hy1
namespace GlobalTheory.UnipFrame
theorem _root_.solution (a b : Fin r) :
    H.h (nE Fr y hy1 (Fr.es a)) (nE Fr y hy1 (Fr.f b.castSucc)) = H.h (Fr.es a) (Fr.f b.castSucc) := by
  rw [n_es, n_e, ye Fr y hy1, es_e]
end GlobalTheory.UnipFrame
