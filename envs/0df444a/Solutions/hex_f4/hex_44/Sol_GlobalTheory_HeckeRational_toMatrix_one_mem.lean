-- Prove2me | solution 1 for GlobalTheory.HeckeRational.toMatrix_one_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:02:29.068596+00:00
-- url     : https://prove2.me/submissions/3372d42e-6501-43e1-ac0d-f131a305054b

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_c9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemCmComplexOfPow
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasRatBasisOfAct
import Definitions.hex_33.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefActionReprMemSubfield
import Definitions.hex_2e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReprMemOfBasisRational

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HeckeRational
open Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Bridge Formalism.L2.Theta
open scoped TensorProduct
variable {D : D7}
namespace GlobalTheory.HeckeRational
theorem _root_.solution {K M ι : Type} [Field K] [AddCommGroup M] [Module K M] [Fintype ι] [DecidableEq ι] (F : Subfield K)
    (b : Module.Basis ι K M) (i j : ι) : LinearMap.toMatrix b b (1 : Module.End K M) i j ∈ F := by
  rw [LinearMap.toMatrix_one, Matrix.one_apply]
  split_ifs
  · exact F.one_mem
  · exact F.zero_mem
end GlobalTheory.HeckeRational
