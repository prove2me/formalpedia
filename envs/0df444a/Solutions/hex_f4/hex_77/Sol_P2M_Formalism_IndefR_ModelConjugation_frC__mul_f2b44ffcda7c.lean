-- Prove2me | solution 1 for P2M_Formalism_IndefR_ModelConjugation_frC__mul_f2b44ffcda7c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:33.284079+00:00
-- url     : https://prove2.me/submissions/48b171c4-f17f-4cfa-92a4-8198f8288f12

import Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
import Definitions.hex_1a.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesParameterPos
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_41.hex_15.Def_Formalism_LocalToGlobal_IndefiniteReal_RankZerothComponentEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open Formalism Formalism.IndefR Formalism.IndefR.ModelConjugation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.ModelConjugation
theorem _root_.solution (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (τ : D.what₂.Tau) : frC' X τ * frC X τ = 1 := by
  unfold frC frC'
  rw [← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip]
  exact Matrix.map_one _ (map_zero _) (map_one _)
end Formalism.IndefR.ModelConjugation
