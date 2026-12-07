-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.evI_epsF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:23:19.0116+00:00
-- url     : https://prove2.me/submissions/2d2f989d-65ba-4da6-a4ed-104b494f4334

import Definitions.hex_5c.hex_60.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThetaBox
import Definitions.hex_ad.hex_c3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SecondFromFirstStatement
import Definitions.hex_58.hex_55.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FinLevel
import Theorems.hex_bb.hex_e3.Thm_GlobalTheory_ThK_Dbl_epsF_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GroundTheory.Automorphic.GJMatrix GroundTheory.Global GlobalTheory.HeisSchA
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (t : AF F) : evI F (epsF F * t) = 0 := by
  rw [epsF_mul]; exact map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace F)
end GlobalTheory.ThK.Dbl
