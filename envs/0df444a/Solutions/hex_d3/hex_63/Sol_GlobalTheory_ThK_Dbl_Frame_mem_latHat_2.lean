-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.Frame.mem_latHat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T06:31:30.638359+00:00
-- url     : https://prove2.me/submissions/38959309-144e-4190-bf9f-27dafbcdb17d

import Mathlib
import Definitions.hex_f0.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameB
import Definitions.hex_84.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSiegelHProjArchEq
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_89.hex_24.Thm_GlobalTheory_ThK_Dbl_Hgt_mem_latHat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Frame
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
open Formalism.UG (bc)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
theorem _root_.solution (hL : Y.L.FG) (z : Fin n → AE F E) :
    z ∈ latHat Y ↔ eF F • z = z ∧ ∀ v, compFin F E v ∘ z ∈ latLoc F Y.L v := by
  first
  | exact ⟨(fun hh1 => ⟨((((GlobalTheory.ThK.Dbl.Hgt.mem_latHat hL z)).mp hh1)).1, (fun v => (((((GlobalTheory.ThK.Dbl.Hgt.mem_latHat hL z)).mp hh1)).2 v))⟩), (fun hh2 => hh1)⟩
  | (intros; exact ⟨(fun hh1 => ⟨((((GlobalTheory.ThK.Dbl.Hgt.mem_latHat hL z)).mp hh1)).1, (fun v => (((((GlobalTheory.ThK.Dbl.Hgt.mem_latHat hL z)).mp hh1)).2 v))⟩), (fun hh2 => hh1)⟩)
  | (apply GlobalTheory.ThK.Dbl.Hgt.mem_latHat <;> first | assumption | infer_instance)
