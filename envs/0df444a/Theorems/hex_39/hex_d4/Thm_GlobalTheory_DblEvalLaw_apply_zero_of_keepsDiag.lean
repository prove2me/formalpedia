-- Prove2me | Theorems.hex_39.hex_d4.Thm_GlobalTheory_DblEvalLaw_apply_zero_of_keepsDiag
-- name    : GlobalTheory.DblEvalLaw.apply_zero_of_keepsDiag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:45:14.605495+00:00
-- url     : https://prove2.me/theorems/39d49b9f-11cc-51ae-a8e8-e20dedd5e4fa
-- title:
--   Dbl Eval Law: apply zero of keeps Diag
-- statement:
--   The Dbl Eval Law construction uses the apply zero of keeps Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSymplecticDoubledHermitian.lean#L204-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSymplecticDoubledHermitian.lean#L204-L241

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticDoubledHermitian
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
noncomputable section
open GlobalTheory GlobalTheory.DblEvalLaw
open Matrix
variable {R A : Type} [CommRing R] [Invertible (2 : R)] [CommRing A] [Algebra R A] {c : A →ₐ[R] A}
  {α β m' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype m'] [DecidableEq m']
  (e : m' ⊕ m' ≃ β)

theorem GlobalTheory.DblEvalLaw.apply_zero_of_keepsDiag {C : TestClass R} {ψ : AddChar R ℂ} {ξ : A} {JA : Matrix α α A} {J : Matrix m' m' A}
    {JB : Matrix β β A} (hJB : JB = blkMat e J (-J)) {κ : Type} [Fintype κ] {d : Darboux (symp c ξ JA JB) κ}
    {dd : Darboux (symp c ξ JA (WeilM.dbl JB)) (κ ⊕ κ)} (hdd : IsDblCoord c ξ JA JB d dd) {χ : Aˣ →* Circle}
    {om : UG c JB →* Module.End ℂ ((κ → R) → ℂ)} {omd : UG c (WeilM.dbl JB) →* Module.End ℂ ((κ ⊕ κ → R) → ℂ)}
    (hs : IsSplitting C ψ dd (actB c) omd) (hS : SiegelRule c C ψ ξ JA (WeilM.dbl JB) dd χ (diagCols β) omd)
    (hbox : ∀ (g : UG c JB) (gd : UG c (WeilM.dbl JB)),
      ((gd : GL (β ⊕ β) A) : Matrix (β ⊕ β) (β ⊕ β) A) = fromBlocks ((g : GL β A) : Matrix β β A) 0 0 1 →
      ∀ φ₁ ∈ C.sp κ, ∀ φ₂ ∈ C.sp κ, omd gd (boxFun φ₁ φ₂) = boxFun (om g φ₁) φ₂)
    (hΔ : ∀ u : Matrix α β A, (∀ i, u i ∈ diagSub A e) → (d.e u).1 = 0)
    (hev : LinearMap.proj (R := ℂ) (φ := fun _ : (κ ⊕ κ → R) => ℂ) 0 ∈ C.adm (κ ⊕ κ))
    (hsp : ∀ φ₁ ∈ C.sp κ, ∀ φ₂ ∈ C.sp κ, boxFun φ₁ φ₂ ∈ C.sp (κ ⊕ κ)) (hne : ∃ φ ∈ C.sp κ, φ 0 ≠ 0)
    (g : UG c JB) (hg : (g : GL β A) ∈ Formalism.UG.stabGL (diagSub A e)) (φ : (κ → R) → ℂ) (hφ : φ ∈ C.sp κ) :
    om g φ 0 = (χ (GeneralLinearGroup.det (leviGL e ⟨g, hg⟩)) : ℂ) *
      (((C.modu (Units.map (Algebra.norm R : A →* R) (GeneralLinearGroup.det (leviGL e ⟨g, hg⟩))) : ℝ) ^
        ((Fintype.card α : ℝ) / 2) : ℝ) : ℂ) * φ 0 := by sorry
