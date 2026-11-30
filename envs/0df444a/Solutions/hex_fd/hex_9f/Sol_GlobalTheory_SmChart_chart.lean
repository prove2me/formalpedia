-- Prove2me | solution 1 for GlobalTheory.SmChart.chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:41:09.390107+00:00
-- url     : https://prove2.me/submissions/a6542601-5408-4714-9e4c-3febc4a1aee5

import Mathlib
import Definitions.hex_f6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinMulti
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_46.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ISmulOneMemUnitaryLie
import Definitions.hex_e8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsLieIff
import Theorems.hex_d2.hex_56.Thm_GlobalTheory_SmChart_oneProd_zero
import Theorems.hex_74.hex_e8.Thm_GlobalTheory_SmChart_oneProd_mem
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_SmChart_isUnit_two
import Theorems.hex_6a.hex_c0.Thm_GlobalTheory_SmChart_cay_one
import Theorems.hex_03.hex_24.Thm_GlobalTheory_SmChart_cay_inj
import Theorems.hex_97.hex_38.Thm_GlobalTheory_SmChart_cay_mem
import Theorems.hex_17.hex_35.Thm_GlobalTheory_SmChart_hasStrictFDerivAt_cay
import Theorems.hex_c8.hex_66.Thm_GlobalTheory_SmChart_contDiffAt_cay
import Theorems.hex_c3.hex_34.Thm_GlobalTheory_SmChart_lin_apply
import Theorems.hex_ff.hex_a9.Thm_GlobalTheory_SmChart_hasStrictFDerivAt_oneProd
import Theorems.hex_ff.hex_ed.Thm_GlobalTheory_SmChart_contDiff_oneProd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MeasureTheory Matrix Formalism.MainNotions.S GlobalTheory.Ell Filter
open scoped InnerProductSpace ContDiff Topology
open GlobalTheory GlobalTheory.SmChart
variable {n : ℕ}
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace GlobalTheory.SmChart
theorem _root_.solution (G : Matrix (Fin n) (Fin n) ℂ) (hG : IsUnit G) :
    ∃ (d : ℕ) (Y : Fin d → Matrix (Fin n) (Fin n) ℂ), (∀ i, Y i ∈ lieOf G) ∧
      ∃ (U : Set (Matrix (Fin n) (Fin n) ℂ)) (φ : Matrix (Fin n) (Fin n) ℂ → (Fin d → ℝ)),
        IsOpen U ∧ (1 : Matrix (Fin n) (Fin n) ℂ) ∈ U ∧ ContDiffOn ℝ ∞ φ U ∧
        ∀ g ∈ U, g ∈ Formalism.QuantumDeterminants.UH G → oneProd Y (φ g) = g := by
  classical
  let L := lieSub G
  let d := Module.finrank ℝ L
  let b := Module.finBasis ℝ L
  let Y : Fin d → Matrix (Fin n) (Fin n) ℂ := fun i => (b i : Matrix (Fin n) (Fin n) ℂ)
  have hY : ∀ i, Y i ∈ lieOf G := fun i => (b i).2
  refine ⟨d, Y, hY, ?_⟩
  let ψ : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ := L.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hψ : ∀ t, ψ t = lin Y t := by
    intro t
    simp [ψ, lin_apply, Y, Module.Basis.equivFun_symm_apply]
    try rfl
  have hinj : LinearMap.ker ψ = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact Subtype.val_injective.comp b.equivFun.symm.injective
  obtain ⟨Q0, hQ0⟩ := ψ.exists_leftInverse_of_injective hinj
  let Q : Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap Q0
  have hQψ : ∀ t, Q (ψ t) = t := fun t => LinearMap.congr_fun hQ0 t
  have hback : ∀ X ∈ lieOf G, ψ (Q X) = X := by
    intro X hX
    have e : X = ψ (b.equivFun ⟨X, hX⟩) := by simp [ψ]
    rw [e, hQψ]
  let f : (Fin d → ℝ) → (Fin d → ℝ) := fun t => Q (cay (oneProd Y t))
  have hcay : HasStrictFDerivAt (cay : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
      (1 : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ) (oneProd Y 0) := by
    rw [oneProd_zero]; exact hasStrictFDerivAt_cay
  have hΦ := hcay.comp (0 : Fin d → ℝ) (hasStrictFDerivAt_oneProd Y)
  have hf := Q.hasStrictFDerivAt.comp (0 : Fin d → ℝ) hΦ
  have hf' : HasStrictFDerivAt f
      ((ContinuousLinearEquiv.refl ℝ (Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) 0 := by
    refine hf.congr_fderiv ?_
    ext1 t
    change Q (lin Y t) = t
    rw [← hψ]
    exact hQψ t
  let W : Set (Fin d → ℝ) := {t | IsUnit (oneProd Y t + 1)}
  have hW : IsOpen W :=
    Continuous.isOpen_preimage ((contDiff_oneProd Y).continuous.add continuous_const) _ Units.isOpen
  have hfW : ContDiffOn ℝ ∞ f W := by
    intro t ht
    exact (Q.contDiff.contDiffAt.comp t ((contDiffAt_cay ht).comp t (contDiff_oneProd Y).contDiffAt)).contDiffWithinAt
  have hf0 : f 0 = 0 := by
    show Q (cay (oneProd Y 0)) = 0
    rw [oneProd_zero, cay_one, map_zero]
  have h0W : (0 : Fin d → ℝ) ∈ W := by
    show IsUnit (oneProd Y 0 + 1)
    rw [oneProd_zero]; exact isUnit_two
  have hfc : ContDiffAt ℝ ∞ f 0 := hfW.contDiffAt (hW.mem_nhds h0W)
  let e := hfc.toOpenPartialHomeomorph f hf'.hasFDerivAt (by simp)
  have hecoe : (e : (Fin d → ℝ) → (Fin d → ℝ)) = f := rfl
  let Gd : Set (Fin d → ℝ) := W ∩ fderiv ℝ f ⁻¹'
    Set.range (ContinuousLinearEquiv.toContinuousLinearMap : ((Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) → _)
  have hGd : IsOpen Gd :=
    (hfW.continuousOn_fderiv_of_isOpen hW (by simp)).isOpen_inter_preimage hW ContinuousLinearEquiv.isOpen
  have h0s : (0 : Fin d → ℝ) ∈ e.source := hfc.mem_toOpenPartialHomeomorph_source hf'.hasFDerivAt (by simp)
  have he0 : e.symm 0 = 0 := by
    have h2 := e.left_inv h0s
    have h3 : e 0 = 0 := hf0
    rw [h3] at h2
    exact h2
  let T : Set (Fin d → ℝ) := e.target ∩ e.symm ⁻¹' Gd
  have hT : IsOpen T := e.isOpen_inter_preimage_symm hGd
  have h0T : (0 : Fin d → ℝ) ∈ T := by
    refine ⟨?_, ?_⟩
    · have := hfc.image_mem_toOpenPartialHomeomorph_target hf'.hasFDerivAt (by simp)
      rwa [hf0] at this
    · show e.symm 0 ∈ Gd
      rw [he0]
      refine ⟨h0W, ?_⟩
      exact ⟨ContinuousLinearEquiv.refl ℝ (Fin d → ℝ), hf'.hasFDerivAt.fderiv.symm⟩
  have hsymm : ∀ a ∈ T, ContDiffAt ℝ ∞ e.symm a := by
    intro a ha
    obtain ⟨haT, haW, L', hL'⟩ := ha
    have hc : ContDiffAt ℝ ∞ f (e.symm a) := hfW.contDiffAt (hW.mem_nhds haW)
    have hd : DifferentiableAt ℝ f (e.symm a) := hc.differentiableAt (by simp)
    refine e.contDiffAt_symm haT (f₀' := L') ?_ hc
    rw [hecoe, hL']
    exact hd.hasFDerivAt
  let K : Matrix (Fin n) (Fin n) ℂ → (Fin d → ℝ) := fun g => Q (cay g)
  let V : Set (Matrix (Fin n) (Fin n) ℂ) := {g | IsUnit (g + 1)}
  have hV : IsOpen V := Continuous.isOpen_preimage (continuous_id.add continuous_const) _ Units.isOpen
  have hK : ∀ g ∈ V, ContDiffAt ℝ ∞ K g := fun g hg => Q.contDiff.contDiffAt.comp g (contDiffAt_cay hg)
  have hKc : ContinuousOn K V := fun g hg => (hK g hg).continuousAt.continuousWithinAt
  refine ⟨V ∩ K ⁻¹' T, fun g => e.symm (K g), hKc.isOpen_inter_preimage hV hT, ⟨isUnit_two, ?_⟩, ?_, ?_⟩
  · show Q (cay 1) ∈ T
    rw [cay_one, map_zero]
    exact h0T
  · intro g hg
    exact ((hsymm _ hg.2).comp g (hK g hg.1)).contDiffWithinAt
  · intro g hg hgG
    have haT : K g ∈ T := hg.2
    have h1 : e (e.symm (K g)) = K g := e.right_inv haT.1
    have h2 : e.symm (K g) ∈ Gd := haT.2
    have hu : IsUnit (oneProd Y (e.symm (K g)) + 1) := h2.1
    have h3 : Q (cay (oneProd Y (e.symm (K g)))) = Q (cay g) := h1
    have e1 : cay (oneProd Y (e.symm (K g))) = cay g := calc
      cay (oneProd Y (e.symm (K g))) = ψ (Q (cay (oneProd Y (e.symm (K g))))) :=
          (hback _ (cay_mem G _ (oneProd_mem hG Y hY _) hu)).symm
      _ = ψ (Q (cay g)) := congrArg ψ h3
      _ = cay g := hback _ (cay_mem G g hgG hg.1)
    exact cay_inj hu hg.1 e1
end GlobalTheory.SmChart
