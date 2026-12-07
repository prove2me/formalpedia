-- Prove2me | solution 1 for GlobalTheory.HoweLocal.NormLift.evFin_liftV_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:17:42.328973+00:00
-- url     : https://prove2.me/submissions/71a66f58-3c28-48f1-9ff5-db08d14a5069

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_d5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftECompFinOfAt
import Definitions.hex_a7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLiftEEqZero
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
open GlobalTheory GlobalTheory.HoweLocal GlobalTheory.HoweLocal.NormLift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.HoweLocal.NormLift
theorem _root_.solution {u v : Pl F} (h : u ≠ v) (b : Fv F v) : evFin F u (GlobalTheory.LatVac.liftV v b) = 0 :=
  GlobalTheory.AdelicU.evalV_singleFin_ne h b
end GlobalTheory.HoweLocal.NormLift
