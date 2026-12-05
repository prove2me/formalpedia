-- Prove2me | solution 1 for GlobalTheory.RatWeilOp.funLeft_pure_levi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:13:04.775143+00:00
-- url     : https://prove2.me/submissions/3b167743-0387-4296-b661-400d4618f050

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_3a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasRationalWeilOperatorLeviBlock
import Theorems.hex_49.hex_a7.Thm_GlobalTheory_RatWeilOp_evIHom_apply
import Theorems.hex_bc.hex_fd.Thm_GlobalTheory_RatWeilOp_evI_algebraMap
import Theorems.hex_65.hex_b2.Thm_GlobalTheory_RatWeilOp_mulVecCLE_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.RatWeilOp
variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Type} [Field F] [NumberField F]
open scoped Classical
theorem solution {g h : Matrix κ κ F} (hI1 : hᵀ.map (mixedEmbedding F) * g.map (mixedEmbedding F) = 1)
    (hI2 : g.map (mixedEmbedding F) * hᵀ.map (mixedEmbedding F) = 1) (f : SInf F κ) (φ : ∀ v : Pl F, (κ → Fv F v) → ℂ) :
    LinearMap.funLeft ℂ ℂ (fun x : κ → AF F => hᵀ.map (algebraMap F (AF F)) *ᵥ x) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) =
      GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mulVecCLE _ _ hI1 hI2) f)
        (fun v => LinearMap.funLeft ℂ ℂ (fun x : κ → Fv F v => hᵀ.map (algebraMap F (Fv F v)) *ᵥ x) (φ v)) := by
  funext x
  simp only [LinearMap.funLeft_apply, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure, Function.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, mulVecCLE_apply]
  congr 1
  · congr 1
    funext i
    rw [← evIHom_apply, RingHom.map_mulVec, Matrix.map_map]
    have e : (evIHom ∘ algebraMap F (AF F)) = mixedEmbedding F := funext fun c => evI_algebraMap c
    rw [e]
    rfl
  · refine finprod_congr fun v => congrArg (φ v) (funext fun i => ?_)
    rw [← AlgHom.coe_toRingHom, RingHom.map_mulVec, Matrix.map_map]
    have e : ((evFin F v : AF F →+* Fv F v) ∘ algebraMap F (AF F)) = algebraMap F (Fv F v) :=
      funext fun c => (evFin F v).commutes c
    rw [e]
    rfl
