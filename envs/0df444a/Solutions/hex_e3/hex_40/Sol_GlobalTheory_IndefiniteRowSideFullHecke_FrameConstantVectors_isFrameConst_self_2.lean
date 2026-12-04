-- Prove2me | solution 2 for GlobalTheory.IndefiniteRowSideFullHecke.FrameConstantVectors.isFrameConst_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:18:04.166678+00:00
-- url     : https://prove2.me/submissions/1b3973f0-e582-4f89-a0a0-4f52b4023f69

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_40.hex_50.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FrameConstantTwistFactor
import Theorems.hex_00.hex_63.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FrameConstantVectors_frameVec_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FrameConstantVectors
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Datum
  Formalism.IndefR.FWT Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.FD (Frame)
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.IndefiniteRowSideFullHecke.FrameConstantVectors
theorem _root_.solution (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) {vac : WO S T → ℂ} (hv : vac ≠ 0)
    (g : GA D T) : IsFrameConst om vac g (frameVec om vac g) 1 :=
  ⟨frameVec_ne_zero om hv g, (one_smul _ _).symm⟩
end GlobalTheory.IndefiniteRowSideFullHecke.FrameConstantVectors
