-- Prove2me | solution 1 for GlobalTheory.DualCoef.exists_dual_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:35:26.343138+00:00
-- url     : https://prove2.me/submissions/d7d1b493-1a32-4f11-9ceb-6ca8faa4729c

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteSmoothIrreducible
import Definitions.hex_c7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorProductDefiniteUnitaryLocalModelsIrreducib
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_3f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCoefficientSpaceDualDiscreteSeriesModelPos
import Theorems.hex_a4.hex_a9.Thm_GlobalTheory_DualCoef_tensRep_apply
import Theorems.hex_d3.hex_b9.Thm_GlobalTheory_DualCoef_exists_contragredient_tensor
import Theorems.hex_b3.hex_a9.Thm_GlobalTheory_DualCoef_nontrivial_dual_tensor
import Theorems.hex_8e.hex_b5.Thm_GlobalTheory_DualCoef_coe_locRep
import Theorems.hex_64.hex_20.Thm_GlobalTheory_DualCoef_locRep_of_one
import Theorems.hex_0a.hex_14.Thm_GlobalTheory_DualCoef_infMat_of_fin
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c6.hex_60.Thm_Formalism_UG_tensRep_apply
import Theorems.hex_d2.hex_ca.Thm_GlobalTheory_DefLift_AllPlus_finite_smooth_irreducible
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_fa.hex_f2.Thm_GlobalTheory_DefLift_AllPlus_unfr_mem
import Theorems.hex_e6.hex_7f.Thm_GlobalTheory_DefLift_piTensor_irreducible
import Theorems.hex_28.hex_98.Thm_GlobalTheory_DefLift_rep_unfr
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_37.hex_96.Thm_GlobalTheory_FockCompare_RealAction_infMat_mem_UH
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_6e.hex_c0.Thm_GlobalTheory_Mem_VolExists_continuous_infMat
import Theorems.hex_2a.hex_af.Thm_GlobalTheory_PointAtPlaceHom_atTau_spec
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.DualCoef
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace GlobalTheory.DualCoef
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S), IsInfFam θ → AllPlus M → ∃ (c : CoefA V) (pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ), c.Is ∧ IsDualPair θ M c pr ∧ Function.Surjective pr := by
  intro D θ V S M hθ hall
  classical
  have hfsi := AllPlus.finite_smooth_irreducible D V S M hall
  have hs : ∀ τ, M.sm τ = ⊤ := fun τ => (hfsi τ).2.1
  have : ∀ τ, FiniteDimensional ℂ (M.H τ) := fun τ => (hfsi τ).1
  let r : ∀ τ, GA D V →* Module.End ℂ (M.sm τ) := fun τ => locRep hθ M τ (hs τ)
  have hr : ∀ τ g (v : M.sm τ), (r τ g v : M.H τ) = M.rep τ (infMat D.sp.cm.sig V.gram (θ τ) g) v :=
    fun τ g v => coe_locRep hθ M τ (hs τ) g v
  have hid : ∀ τ k, infMat D.sp.cm.sig V.gram (θ τ) k = 1 → r τ k = LinearMap.id :=
    fun τ k hk => locRep_of_one hθ M τ (hs τ) hk
  have hu : ∀ τ g (v : M.sm τ), ‖r τ g v‖ = ‖v‖ := by
    intro τ g v
    obtain ⟨-, -, ⟨-, hn, -⟩, -⟩ := M.ds τ
    show ‖(r τ g v : M.H τ)‖ = ‖(v : M.H τ)‖
    rw [hr]
    exact hn _ (frame_mem M τ (GlobalTheory.FockCompare.RealAction.infMat_mem_UH hθ V g τ)) v
  have hc : ∀ τ (v : M.sm τ), Continuous fun g => r τ g v := by
    intro τ v
    obtain ⟨-, -, ⟨-, -, hcont⟩, -⟩ := M.ds τ
    have hm : Continuous fun g : GA D V => M.fr τ * infMat D.sp.cm.sig V.gram (θ τ) g * (M.fr τ)⁻¹ :=
      (continuous_const.mul (GlobalTheory.Mem.VolExists.continuous_infMat V.gram (hθ τ))).mul continuous_const
    have hv : Continuous fun g : GA D V => M.σ τ (M.fr τ * infMat D.sp.cm.sig V.gram (θ τ) g * (M.fr τ)⁻¹) v :=
      (hcont (v : M.H τ)).comp_continuous hm
        fun g => frame_mem M τ (GlobalTheory.FockCompare.RealAction.infMat_mem_UH hθ V g τ)
    refine continuous_induced_rng.2 ?_
    convert hv using 1
    funext g
    exact hr τ g v
  have hat : ∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ τ', τ' ≠ τ → r τ' (atTau θ V τ g) = LinearMap.id :=
    fun τ g hg τ' hne => hid τ' _ ((GlobalTheory.PointAtPlaceHom.atTau_spec hθ V τ hg).2.2 τ' hne)
  have hsingle : ∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), (fun τ' => r τ' (atTau θ V τ g)) =
      Function.update (fun τ' => (LinearMap.id : Module.End ℂ (M.sm τ'))) τ (r τ (atTau θ V τ g)) := by
    intro τ g hg
    funext τ'
    by_cases h : τ' = τ
    · subst h
      rw [Function.update_self]
    · rw [Function.update_of_ne h, hat τ g hg τ' h]
  have hi : ∀ U : Submodule ℂ (⨂[ℂ] τ, M.sm τ), (∀ g, ∀ x ∈ U, tensRep r g x ∈ U) → U = ⊥ ∨ U = ⊤ := by
    intro U hU
    let σ' : ∀ τ, Matrix.unitaryGroup (Fin V.rank) ℂ → Module.End ℂ (M.sm τ) :=
      fun τ u => r τ (atTau θ V τ (unfr M τ u))
    have hσ' : ∀ τ u (x : M.sm τ), (σ' τ u x : M.H τ) = M.σ τ u x := by
      intro τ u x
      show (r τ _ x : M.H τ) = _
      rw [hr, (GlobalTheory.PointAtPlaceHom.atTau_spec hθ V τ (hall.unfr_mem τ u)).2.1, rep_unfr]
    refine GlobalTheory.DefLift.piTensor_irreducible σ' ?_ U ?_
    · intro τ U' hU'
      rcases (hfsi τ).2.2 (U'.map (M.sm τ).subtype) (by
          rintro u _ ⟨x, hx, rfl⟩
          exact ⟨σ' τ u x, hU' u x hx, hσ' τ u x⟩) with h | h
      · left
        rw [eq_bot_iff]
        intro x hx
        have hx' : (x : M.H τ) ∈ U'.map (M.sm τ).subtype := ⟨x, hx, rfl⟩
        rw [h, Submodule.mem_bot] at hx'
        exact (Submodule.mem_bot ℂ).2 (Subtype.ext hx')
      · right
        rw [Submodule.eq_top_iff']
        intro x
        obtain ⟨y, hy, hxy⟩ := (show (x : M.H τ) ∈ U'.map (M.sm τ).subtype by rw [h]; trivial)
        rwa [Subtype.ext hxy] at hy
    · intro τ u x hx
      have hg := hall.unfr_mem τ u
      have := hU (atTau θ V τ (unfr M τ u)) x hx
      rwa [tensRep_apply, hsingle τ _ hg] at this
  obtain ⟨κ, _, ρ, e, h1, h2, h3, h4⟩ := exists_contragredient_tensor r hu hc hi
  have hT1 : ∀ k ∈ GfC V, tensRep r k = 1 := by
    intro k hk
    rw [tensRep_apply]
    have : (fun τ => r τ k) = fun τ => (LinearMap.id : Module.End ℂ (M.sm τ)) :=
      funext fun τ => hid τ k (infMat_of_fin (θ τ) hk)
    rw [this, PiTensorProduct.map_id, Module.End.one_eq_id]
  have hnt : ∀ τ, Nontrivial (M.sm τ) := by
    intro τ
    obtain ⟨-, hnt, -⟩ := M.ds τ
    obtain ⟨v, hv⟩ := exists_ne (0 : M.H τ)
    refine nontrivial_of_ne (⟨v, by rw [hs τ]; trivial⟩ : M.sm τ) 0 fun h => hv ?_
    exact congrArg Subtype.val h
  have : Nontrivial (Module.Dual ℂ (⨂[ℂ] τ, M.sm τ)) := nontrivial_dual_tensor
  have : Nontrivial (EuclideanSpace ℂ κ) := e.toEquiv.nontrivial
  let c : CoefA V := { W := EuclideanSpace ℂ κ, ρ := ρ }
  refine ⟨c, e.toLinearMap, ⟨?_, h2, h3, inferInstance, h4⟩, ⟨?_, ?_⟩, e.surjective⟩
  · intro k hk
    refine LinearMap.ext fun w => e.injective (LinearMap.ext fun x => ?_)
    show e (ρ k w) x = e w x
    rw [h1, hT1 _ (inv_mem hk), Module.End.one_apply]
  · intro h
    obtain ⟨w, hw⟩ := exists_ne (0 : EuclideanSpace ℂ κ)
    exact hw (e.injective ((LinearMap.congr_fun h w).trans (map_zero e).symm))
  · intro τ g hg w v u huv
    have hspec := GlobalTheory.PointAtPlaceHom.atTau_spec hθ V τ hg
    have hupd : Function.update v τ u = fun τ' => r τ' (atTau θ V τ g) (v τ') := by
      funext τ'
      by_cases h : τ' = τ
      · subst h
        rw [Function.update_self]
        exact Subtype.ext (by rw [hr, hspec.2.1, huv])
      · rw [Function.update_of_ne h, hat τ g hg τ' h, LinearMap.id_apply]
    show e (ρ (atTau θ V τ g) w) _ = e w _
    rw [h1, hupd, ← PiTensorProduct.map_tprod, ← tensRep_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Module.End.one_apply]
end GlobalTheory.DualCoef
