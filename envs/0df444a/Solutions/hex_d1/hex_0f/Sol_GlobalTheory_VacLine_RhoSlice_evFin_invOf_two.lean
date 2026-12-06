-- Prove2me | solution 1 for GlobalTheory.VacLine.RhoSlice.evFin_invOf_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:46:57.809548+00:00
-- url     : https://prove2.me/submissions/c1be5c65-e73a-466d-8ab3-55de3b787b50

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
theorem _root_.solution (v : Pl F) : evFin F v (⅟(2 : AF F)) = (2 : Fv F v)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_ofNat (evFin F v) 2, ← map_mul, invOf_mul_self, map_one]
end GlobalTheory.VacLine.RhoSlice
