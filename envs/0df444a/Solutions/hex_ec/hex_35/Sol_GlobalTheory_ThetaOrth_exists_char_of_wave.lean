-- Prove2me | solution 1 for GlobalTheory.ThetaOrth.exists_char_of_wave
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:21:34.864753+00:00
-- url     : https://prove2.me/submissions/4e83b512-67aa-47d3-8479-8c4e0e074825

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_9d.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitian
import Definitions.hex_4c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatHalfSpanModulatedTranslates
import Definitions.hex_68.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevel
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGenerated
import Definitions.hex_74.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormUnitaryPairAction
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_14.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTranslateOrthogonalOfSupportMovedOff
import Theorems.hex_0e.hex_0e.Thm_GlobalTheory_ThetaOrth_symplO_nsmul
import Theorems.hex_60.hex_0c.Thm_GlobalTheory_ThetaOrth_isHalf_nsmul
import Theorems.hex_7a.hex_a6.Thm_GlobalTheory_ThetaOrth_isHalf_add
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_71.hex_7c.Thm_GlobalTheory_RatSelfDual_symplO_nsmul
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_88.hex_de.Thm_GlobalTheory_SplitScalar_isHalf_add
import Theorems.hex_38.hex_5c.Thm_GlobalTheory_SplitScalar_isHalf_nsmul
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
noncomputable section
open GlobalTheory GlobalTheory.ThetaOrth
variable {D : D7}
open Classical
namespace GlobalTheory.ThetaOrth
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {a : AE D} {Λ : AddSubgroup (WO S T)} (N : ℕ)
    {Ψ : WO S T → ℂ}
    (hΨ : Ψ ∈ Submodule.span ℂ {Ψ : WO S T → ℂ | ∃ x y : WO S T, IsHalf a x ∧ IsHalf (cA D a) y ∧
      Ψ = fun t => ψ (symplO S T t y) * halfInd a Λ (t + x)}) :
    ∃ q ∈ charSpan ψ S T (cA D a), ∀ t : WO S T, IsHalf a t → N • t ∈ Λ → Ψ (N • t) = q t := by
  induction hΨ using Submodule.span_induction with
  | mem Ψ h =>
    obtain ⟨x, y, hx, hy, rfl⟩ := h
    by_cases hxΛ : x ∈ Λ
    · refine ⟨fun t => ψ (symplO S T t (N • y)), Submodule.subset_span ⟨N • y, isHalf_nsmul hy N, rfl⟩, fun t ht htΛ => ?_⟩
      have h1 : halfInd a Λ (N • t + x) = 1 :=
        if_pos ⟨Λ.add_mem htΛ hxΛ, isHalf_add (isHalf_nsmul ht N) hx⟩
      show ψ (symplO S T (N • t) y) * halfInd a Λ (N • t + x) = _
      rw [h1, mul_one, symplO_nsmul]
    · refine ⟨0, Submodule.zero_mem _, fun t ht htΛ => ?_⟩
      have h1 : halfInd a Λ (N • t + x) = 0 := if_neg fun h => hxΛ (by
        have := Λ.sub_mem h.1 htΛ
        rwa [add_sub_cancel_left] at this)
      show ψ (symplO S T (N • t) y) * halfInd a Λ (N • t + x) = 0
      rw [h1, mul_zero]
  | zero => exact ⟨0, Submodule.zero_mem _, fun _ _ _ => rfl⟩
  | add Ψ₁ Ψ₂ _ _ h₁ h₂ =>
    obtain ⟨q₁, m₁, e₁⟩ := h₁
    obtain ⟨q₂, m₂, e₂⟩ := h₂
    exact ⟨q₁ + q₂, Submodule.add_mem _ m₁ m₂, fun t ht hΛ => by
      rw [Pi.add_apply, Pi.add_apply, e₁ t ht hΛ, e₂ t ht hΛ]⟩
  | smul c Ψ _ h =>
    obtain ⟨q, m, e⟩ := h
    exact ⟨c • q, Submodule.smul_mem _ c m, fun t ht hΛ => by
      rw [Pi.smul_apply, Pi.smul_apply, e t ht hΛ]⟩
end GlobalTheory.ThetaOrth
