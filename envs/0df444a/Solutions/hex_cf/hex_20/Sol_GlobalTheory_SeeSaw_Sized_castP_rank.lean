-- Prove2me | solution 1 for GlobalTheory.SeeSaw.Sized.castP_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:28:09.509729+00:00
-- url     : https://prove2.me/submissions/d5de7f3f-d48f-4ffb-bb42-7b13fd7a820b

import Mathlib
import Definitions.hex_a4.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StabOrd
import Definitions.hex_6c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnFramesRdApply
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw
variable {D : D7}
attribute [instance] ClsK.fin
attribute [instance] ClsT.fin
open GlobalTheory.SeeSaw.Sized
namespace GlobalTheory.SeeSaw.Sized
theorem _root_.solution {p q : ℕ} (P : PolF D q p) : castP (D := D) (rfl : p = p) (rfl : q = q) P = P := by
  have : (fun v : FVar D q p => ((v.1, Fin.cast rfl v.2.1, Fin.cast rfl v.2.2) : FVar D q p)) = id := by funext v; rfl
  unfold castP
  rw [this]; exact MvPolynomial.rename_id_apply P
end GlobalTheory.SeeSaw.Sized
