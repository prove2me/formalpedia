-- Prove2me | solution 1 for Formalism.L2.SG.Pf.glob_schur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:09:34.243263+00:00
-- url     : https://prove2.me/submissions/50420382-c19e-4482-ad4d-ea0fe323693a

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_b1.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrExistsMeasRep
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_e9.hex_0c.Def_Lemmata_GeneralBFactRightLast_Slot
import Definitions.hex_b6.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsBij
import Theorems.hex_01.hex_71.Thm_Formalism_L2_SG_Pf_tens_continuous
import Theorems.hex_a1.hex_34.Thm_Formalism_L2_SG_Pf_loc_schur
import Theorems.hex_d6.hex_1d.Thm_Formalism_L2_SG_Pf_orbit_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_26.hex_96.Thm_Formalism_L2_SG_ProjRows_isURep_of_on
import Theorems.hex_19.hex_80.Thm_Formalism_L2_SG_ProjRows_phInf_eq
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows Formalism.L2.SG.RowsDef
variable (I : AutInst) {H : InfinitePlace I.F → Type} [∀ v, NormedAddCommGroup (H v)]
  [∀ v, InnerProductSpace ℂ (H v)]
  {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
namespace Formalism.L2.SG.Pf
theorem _root_.solution (σ : ∀ v, Matrix (Fin I.n) (Fin I.n) ℂ → (H v →L[ℂ] H v)) (dv : InfinitePlace I.F → ℝ)
    (w : ∀ v, H v)
    (hU : ∀ v, IsURepOn (UJset (I.ε v)) (σ v)) (hF : ∀ v, IsFdeg (Formalism.REAL.muG (I.ε v)) (σ v) (dv v))
    (hw : ∀ v, ‖w v‖ = 1) (hL : ∀ v, Integrable (phLoc (ε := I.ε v) (σ v) (w v) (dv v)) (Formalism.REAL.muG (I.ε v)))
    (σs : I.Ginf → (Hs →L[ℂ] Hs)) (tens : (∀ v, H v) → Hs) (htens : I.IsHilbTensor σ σs tens) (u : Hs) :
    Integrable (fun g => phInf I σ w dv g * ⟪u, σs g (tens w)⟫_ℂ) (muInf I) ∧
      ∫ g, phInf I σ w dv g * ⟪u, σs g (tens w)⟫_ℂ ∂(muInf I) = ⟪u, tens w⟫_ℂ := by
  classical
  have hρ : ∀ v, IsURep (fun g : Formalism.REAL.UJ (I.ε v) => σ v (umat g)) := fun v => isURep_of_on (hU v)
  have hph : Integrable (phInf I σ w dv) (muInf I) := by
    rw [phInf_eq]; exact Integrable.fintype_prod_dep hL

  set F : I.Ginf → Hs := fun g => σs g (tens w) with hFdef
  have hFc : Continuous F := by
    have : F = tens ∘ fun g v => σ v (umat (g v)) (w v) := by
      funext g; exact orbit_eq I σ σs tens htens w g
    rw [this]
    exact (tens_continuous tens htens.1).comp
      (continuous_pi fun v => ((hρ v).2.2.2 (w v)).comp (continuous_apply v))
  have hF1 : ∀ g, ‖F g‖ = 1 := by
    intro g
    have h1 : ⟪F g, F g⟫_ℂ = 1 := by
      simp only [hFdef]
      rw [orbit_eq I σ σs tens htens w g, htens.1]
      refine Finset.prod_eq_one fun v _ => ?_
      let L : H v →ₗᵢ[ℂ] H v := ⟨(σ v (umat (g v)) : H v →ₗ[ℂ] H v), fun z => (hρ v).2.2.1 (g v) z⟩
      have := L.inner_map_map (w v) (w v)
      simp only [L] at this
      rw [show (σ v (umat (g v))) (w v) = L (w v) from rfl, this, inner_self_eq_norm_sq_to_K, hw v]
      simp
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h1]
    simp
  have hint : ∀ u : Hs, Integrable (fun g => phInf I σ w dv g * ⟪u, F g⟫_ℂ) (muInf I) := by
    intro u
    refine Integrable.mono' (hph.norm.mul_const ‖u‖) (hph.aestronglyMeasurable.mul
      (continuous_const.inner hFc).aestronglyMeasurable) (Filter.Eventually.of_forall fun g => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖⟪u, F g⟫_ℂ‖ ≤ ‖u‖ * ‖F g‖ := norm_inner_le_norm _ _
      _ = ‖u‖ := by rw [hF1, mul_one]
  refine ⟨hint u, ?_⟩

  let Λ : Hs → ℂ := fun u => ∫ g, phInf I σ w dv g * ⟪u, F g⟫_ℂ ∂(muInf I)
  have hadd : ∀ a b, Λ (a + b) = Λ a + Λ b := by
    intro a b
    simp only [Λ, inner_add_left, mul_add]
    exact integral_add (hint a) (hint b)
  have hsmul : ∀ (c : ℂ) a, Λ (c • a) = (starRingEnd ℂ) c * Λ a := by
    intro c a
    simp only [Λ, inner_smul_left]
    rw [← integral_const_mul]
    congr 1; funext g; ring
  let ΛL : Hs →L⋆[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := Λ, map_add' := hadd, map_smul' := fun c a => by rw [hsmul]; rfl }
    (∫ g, ‖phInf I σ w dv g‖ ∂(muInf I)) (fun a => by
      show ‖Λ a‖ ≤ _
      calc ‖Λ a‖ ≤ ∫ g, ‖phInf I σ w dv g‖ * ‖a‖ ∂(muInf I) := by
            refine norm_integral_le_of_norm_le (hph.norm.mul_const ‖a‖) (Filter.Eventually.of_forall fun g => ?_)
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc ‖⟪a, F g⟫_ℂ‖ ≤ ‖a‖ * ‖F g‖ := norm_inner_le_norm _ _
              _ = ‖a‖ := by rw [hF1, mul_one]
        _ = (∫ g, ‖phInf I σ w dv g‖ ∂(muInf I)) * ‖a‖ := integral_mul_const _ _)
  have hΛL : ∀ a, ΛL a = Λ a := fun a => rfl

  let Z : Submodule ℂ Hs :=
    { carrier := {a | Λ a = ⟪a, tens w⟫_ℂ}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [hadd, ha, hb, inner_add_left]
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, Λ, inner_zero_left, mul_zero, integral_zero]
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq] at *; rw [hsmul, ha, inner_smul_left] }
  have hZc : IsClosed (Z : Set Hs) := by
    have : (Z : Set Hs) = {a | ΛL a = ⟪a, tens w⟫_ℂ} := rfl
    rw [this]
    exact isClosed_eq ΛL.continuous (continuous_id.inner continuous_const)

  have hpure : ∀ x, tens x ∈ Z := by
    intro x
    show Λ (tens x) = ⟪tens x, tens w⟫_ℂ
    have e1 : ∀ g : I.Ginf, phInf I σ w dv g * ⟪tens x, F g⟫_ℂ =
        ∏ v, (phLoc (ε := I.ε v) (σ v) (w v) (dv v) (g v) * ⟪x v, σ v (umat (g v)) (w v)⟫_ℂ) := by
      intro g
      simp only [hFdef]
      rw [orbit_eq I σ σs tens htens w g, htens.1, phInf_eq, Finset.prod_mul_distrib]
    simp only [Λ]
    simp_rw [e1]
    rw [integral_fintype_prod_eq_prod (fun v (g : Formalism.REAL.UJ (I.ε v)) =>
      phLoc (ε := I.ε v) (σ v) (w v) (dv v) g * ⟪x v, σ v (umat g) (w v)⟫_ℂ), htens.1]
    exact Finset.prod_congr rfl fun v _ => loc_schur (x v) (hF v) (hw v)
  have hle : Submodule.span ℂ (Set.range tens) ≤ Z := Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact hpure x)
  have : u ∈ closure (Submodule.span ℂ (Set.range tens) : Set Hs) := by rw [htens.2.2.closure_eq]; trivial
  exact (closure_minimal hle hZc) this
end Formalism.L2.SG.Pf
