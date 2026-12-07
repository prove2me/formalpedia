-- Prove2me | solution 1 for GlobalTheory.HoweLocal.continuous_liftV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:17:08.310636+00:00
-- url     : https://prove2.me/submissions/acd44b5d-15d8-4d6c-9d05-a66097962467

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_d5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftECompFinOfAt
import Definitions.hex_a2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLiftV
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweLocal
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.HoweLocal
namespace GlobalTheory.HoweLocal
theorem _root_.solution {F : Type} [Field F] [NumberField F] (v : Pl F) :
    Continuous (GlobalTheory.LatVac.liftV v) := by
  change Continuous (fun a : Fv F v => ((0 : Ainf F), GlobalTheory.AdelicU.singleFin v a))
  exact continuous_const.prodMk (GlobalTheory.AdelicU.continuous_singleFin v)
end GlobalTheory.HoweLocal
