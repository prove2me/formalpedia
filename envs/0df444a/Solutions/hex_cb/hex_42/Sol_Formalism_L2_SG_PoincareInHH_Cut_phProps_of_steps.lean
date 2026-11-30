-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.phProps_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:09:38.738949+00:00
-- url     : https://prove2.me/submissions/d05784f5-856a-428b-8f0f-b192fc88746b

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Theorems.hex_38.hex_26.Thm_Formalism_L2_SG_PoincareInHH_Cut_phWellDef_of_steps
import Theorems.hex_fd.hex_88.Thm_Formalism_L2_SG_PoincareInHH_Cut_phLeftInv_of
import Theorems.hex_69.hex_fd.Thm_Formalism_L2_SG_PoincareInHH_Cut_phMeas_of
import Theorems.hex_97.hex_5b.Thm_Formalism_L2_SG_PoincareInHH_Cut_phProps_of
import Theorems.hex_36.hex_34.Thm_Formalism_L2_SG_PoincareInHH_Cut_wuRph_of_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hKL : X.LevelSubgroupNormalized) (hR : FoldReadyX X) (hS : KsetSplit X u)
    (hN : UnipotentConjugateInLevel X u) (hL : RatLevi X u) (hP : PsiProd X u) : PhProps X u hK := by
  have hWD := phWellDef_of_steps X u hK hS hN
  exact phProps_of X u hK hWD (phMeas_of X u hK hKL hWD hR) (phLeftInv_of X u hK hWD hL hP) (wuRph_of_spec X u)
end Formalism.L2.SG.PoincareInHH.Cut
