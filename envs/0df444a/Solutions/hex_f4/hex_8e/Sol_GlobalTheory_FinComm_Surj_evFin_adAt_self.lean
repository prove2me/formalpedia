-- Prove2me | solution 1 for GlobalTheory.FinComm.Surj.evFin_adAt_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:16:19.910538+00:00
-- url     : https://prove2.me/submissions/a33e3a1a-a8ec-4be6-8f8c-929f10cd5a86

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_49.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalPointModelEval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
open GlobalTheory GlobalTheory.FinComm GlobalTheory.FinComm.Surj
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.FinComm.Surj
theorem _root_.solution (v : Pl F) (a : Fv F v) : evFin F v (adAt v a) = a := by
  show Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F v (sndA F (adAt v a)) = a
  exact evalV_singleFin_self v a
end GlobalTheory.FinComm.Surj
