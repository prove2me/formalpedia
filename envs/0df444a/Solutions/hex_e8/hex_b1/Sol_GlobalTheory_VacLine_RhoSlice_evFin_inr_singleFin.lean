-- Prove2me | solution 1 for GlobalTheory.VacLine.RhoSlice.evFin_inr_singleFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:46:53.653292+00:00
-- url     : https://prove2.me/submissions/b1261d79-c961-46a9-8afc-f307a256aa3f

import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_f6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepSliceFiniteOp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
open GlobalTheory GlobalTheory.VacLine GlobalTheory.VacLine.RhoSlice
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.VacLine.RhoSlice
theorem _root_.solution (v : Pl F) (c : Fv F v) :
    evFin F v (LinearMap.inr F (Ainf F) (Af F) (singleFin v c)) = c :=
  evalV_singleFin_self v c
end GlobalTheory.VacLine.RhoSlice
