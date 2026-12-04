-- Prove2me | Theorems.hex_00.hex_63.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FrameConstantVectors_frameVec_ne_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.FrameConstantVectors.frameVec_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:23:35.226418+00:00
-- url     : https://prove2.me/theorems/0063bb66-1ed9-5b59-af97-8393c7528f55
-- title:
--   Frame Constant Vectors: frame Vec ne zero
-- statement:
--   The Frame Constant Vectors construction uses the frame Vec ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/FrameConstantTwistFactor.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/FrameConstantTwistFactor.lean#L34-L43

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_40.hex_50.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FrameConstantTwistFactor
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

theorem GlobalTheory.IndefiniteRowSideFullHecke.FrameConstantVectors.frameVec_ne_zero (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) {vac : WO S T → ℂ} (hv : vac ≠ 0)
    (g : GA D T) : frameVec om vac g ≠ 0 := by sorry
