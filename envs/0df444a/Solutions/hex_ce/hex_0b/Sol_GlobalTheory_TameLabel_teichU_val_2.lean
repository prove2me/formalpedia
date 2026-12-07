-- Prove2me | solution 2 for GlobalTheory.TameLabel.teichU_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:42:42.339739+00:00
-- url     : https://prove2.me/submissions/cc98da25-7532-4bf8-a976-e3ff4be5cb7e

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameLabelsOfGenerator
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel
open GlobalTheory GlobalTheory.TameLabel
variable {p : ℕ} [Fact p.Prime]
theorem solution (L : GlobalTheory.GLq.LabelDatum p) (a : (ZMod p)ˣ) :
    ((teichU L a : ℂˣ) : ℂ) = L.teich (algebraMap (ZMod p) (Fbar p) (a : ZMod p)) := by 
  rfl
