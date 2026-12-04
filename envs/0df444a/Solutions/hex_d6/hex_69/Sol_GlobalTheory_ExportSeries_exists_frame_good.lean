-- Prove2me | solution 1 for GlobalTheory.ExportSeries.exists_frame_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:30:19.945513+00:00
-- url     : https://prove2.me/submissions/afdc1780-315a-4f20-8fcc-60ca87788632

import Mathlib
import Definitions.hex_96.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPlaceModelPlaceMap
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPureTensorO
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsEtaTildeUnramified
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharOfTrace
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Theorems.hex_f1.hex_74.Thm_GlobalTheory_ExportSeries_exists_onb_posDef
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_AdelicFrame_exists_isFrame
import Theorems.hex_b3.hex_86.Thm_GlobalTheory_GalLift_Vec_exists_isONBasis
import Theorems.hex_64.hex_1a.Thm_GlobalTheory_GalLift_Vec_isCartanInv_one
import Theorems.hex_99.hex_3e.Thm_GlobalTheory_Mem_ThetaNonzero_exists_isCartanInv
import Theorems.hex_8b.hex_4c.Thm_GlobalTheory_Member_vacuum_oriented_exists
import Theorems.hex_9e.hex_36.Thm_GlobalTheory_PlaceModel_isSelfDualC_latFrame
import Theorems.hex_72.hex_f5.Thm_GlobalTheory_SmoothForms_RealPts_gramAt_herm
import Theorems.hex_13.hex_c6.Thm_GlobalTheory_SmoothForms_RealPts_gramAt_unit
import Theorems.hex_57.hex_1f.Thm_GlobalTheory_StdAdelicChar_exists_isStdChar
import Theorems.hex_3f.hex_71.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_isFrame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportSeries
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.ExportSeries
theorem _root_.solution (S T : HSp D) (hS : S.SigOK) (hpos : S.IsPosDef) (hT : T.SigOK) (hr : T.rank ≤ S.rank) :
    ∃ F : Frame S T, F.Good := by
  obtain ⟨ψ, hψ⟩ := GlobalTheory.StdAdelicChar.exists_isStdChar D
  obtain ⟨θ, hθ⟩ := hψ.2.1
  have h1 : ∀ τ, ∃ B : GL (Fin S.rank) ℂ, IsONBasis (gramAt D S τ) 1 B.val S.rank := fun τ =>
    exists_onb_posDef (GlobalTheory.SmoothForms.RealPts.gramAt_herm S τ) (GlobalTheory.SmoothForms.RealPts.gramAt_unit S τ) (by
      have := hS (tauE D τ)
      rwa [hpos] at this)
  choose BS hBS using h1
  have h2 : ∀ τ, ∃ s, IsCartanInv (gramAt D T τ) s := fun τ =>
    GlobalTheory.Mem.ThetaNonzero.exists_isCartanInv (GlobalTheory.SmoothForms.RealPts.gramAt_herm T τ) (GlobalTheory.SmoothForms.RealPts.gramAt_unit T τ)
  choose sT hsT using h2
  choose BT hBT using fun τ => GlobalTheory.GalLift.Vec.exists_isONBasis (hsT τ) (hT (tauE D τ))
  have dS := GlobalTheory.PlaceModel.isSelfDualC_latFrame S
  have dT := GlobalTheory.PlaceModel.isSelfDualC_latFrame T
  obtain ⟨βS, hβS⟩ := GlobalTheory.AdelicFrame.exists_isFrame (F := D.host.F) _ dS.1.fg dS.1.span_eq_top
  obtain ⟨βT, hβT⟩ := GlobalTheory.AdelicFrame.exists_isFrame (F := D.host.F) _ dT.1.fg dT.1.span_eq_top
  obtain ⟨f₀, hf₀⟩ := GlobalTheory.Member.vacuum_oriented_exists D ψ θ hψ hθ S T (fun _ => 1) sT hS hT
    (fun τ => GlobalTheory.GalLift.Vec.isCartanInv_one (hBS τ)) hsT _ _ dS dT
  exact ⟨⟨ψ, θ, sT, BS, BT, _, _, βS, βT, f₀⟩, hr, hBS, hsT, hBT, dS, dT, hβS, hβT, hf₀⟩
end GlobalTheory.ExportSeries
