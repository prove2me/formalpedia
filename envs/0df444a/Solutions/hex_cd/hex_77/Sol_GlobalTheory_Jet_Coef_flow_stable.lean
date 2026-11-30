-- Prove2me | solution 1 for GlobalTheory.Jet.Coef.flow_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:29:06.805739+00:00
-- url     : https://prove2.me/submissions/6244d1b2-955c-4780-b739-28933e254781

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Theorems.hex_04.hex_41.Thm_GlobalTheory_Jet_Coef_rep_one
import Theorems.hex_50.hex_52.Thm_GlobalTheory_Jet_Coef_der_flow
import Theorems.hex_62.hex_40.Thm_GlobalTheory_Jet_Coef_exp_zero_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Coef
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.Jet.Coef
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDer ε σ V E) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X)
    (W : Submodule ℂ V) [FiniteDimensional ℂ W] (hW : ∀ w ∈ W, act E X w ∈ W) :
    ∀ v ∈ W.map V.subtype, σ (NormedSpace.exp X) v ∈ W.map V.subtype := by
  intro v hv
  obtain ⟨w0, hw0, rfl⟩ := Submodule.mem_map.mp hv
  haveI : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  haveI : CompleteSpace W := FiniteDimensional.complete ℝ W
  let B : W →L[ℝ] W := LinearMap.toContinuousLinearMap (((act E X).restrict hW).restrictScalars ℝ)
  have hB : ∀ x : W, ((B x : W) : V) = act E X (x : V) := fun x => rfl
  let u : ℝ → W := fun t => NormedSpace.exp (((1 : ℝ) - t) • B) ⟨w0, hw0⟩
  have hu : ∀ t, HasDerivAt u (-(B (u t))) t := by
    intro t
    have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) B ((1 : ℝ) - t)
    have h2 : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h3 := h1.scomp t h2
    have h4 := (ContinuousLinearMap.apply ℝ W (⟨w0, hw0⟩ : W)).hasFDerivAt.comp_hasDerivAt t h3
    have h5 : HasDerivAt (fun s : ℝ => NormedSpace.exp (((1 : ℝ) - s) • B) (⟨w0, hw0⟩ : W))
        (-(B (NormedSpace.exp (((1 : ℝ) - t) • B) (⟨w0, hw0⟩ : W)))) t := by
      simpa [ContinuousLinearMap.mul_apply, Function.comp_def] using h4
    exact h5
  let b := Module.finBasis ℂ W
  have e1 : ∀ (g : Matrix (Fin n) (Fin n) ℂ) (y : W),
      ∑ i, b.repr y i • σ g (((b i : W) : V) : H) = σ g ((y : V) : H) := by
    intro g y
    conv_rhs => rw [← b.sum_repr y]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
  have e2 : ∀ (g : Matrix (Fin n) (Fin n) ℂ) (y : W),
      ∑ i, b.repr y i • σ g ((act E X ((b i : W) : V) : V) : H) = σ g ((act E X (y : V) : V) : H) := by
    intro g y
    conv_rhs => rw [← b.sum_repr y]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
  have hφ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => σ (NormedSpace.exp ((s : ℂ) • X)) (((u s : W) : V) : H)) 0 t := by
    intro t
    have hsum : HasDerivAt (fun s : ℝ => ∑ i, b.repr (u s) i • σ (NormedSpace.exp ((s : ℂ) • X)) (((b i : W) : V) : H))
        (∑ i, (b.repr (u t) i • σ (NormedSpace.exp ((t : ℂ) • X)) ((act E X ((b i : W) : V) : V) : H) +
          b.repr (-(B (u t))) i • σ (NormedSpace.exp ((t : ℂ) • X)) (((b i : W) : V) : H))) t := by
      refine HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun i s => b.repr (u s) i • σ (NormedSpace.exp ((s : ℂ) • X)) (((b i : W) : V) : H)) fun i _ => ?_
      have hc : HasDerivAt (fun s => b.repr (u s) i) (b.repr (-(B (u t))) i) t := by
        have h5 := (LinearMap.toContinuousLinearMap ((b.coord i).restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt t (hu t)
        exact h5
      exact hc.smul (der_flow hσ hD hX ((b i : W) : V) t)
    have heq : (fun s : ℝ => ∑ i, b.repr (u s) i • σ (NormedSpace.exp ((s : ℂ) • X)) (((b i : W) : V) : H)) =
        fun s : ℝ => σ (NormedSpace.exp ((s : ℂ) • X)) (((u s : W) : V) : H) := funext fun s => e1 _ (u s)
    rw [heq] at hsum
    convert hsum using 1
    rw [Finset.sum_add_distrib, e2, e1, Submodule.coe_neg, Submodule.coe_neg, hB, map_neg, add_neg_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s => (hφ s).differentiableAt) (fun s => (hφ s).deriv) 1 0
  have hu1 : u 1 = ⟨w0, hw0⟩ := by simp [u]
  rw [hu1, exp_zero_smul, rep_one hσ, Complex.ofReal_one, one_smul] at hconst
  exact Submodule.mem_map.mpr ⟨(u 0 : V), (u 0).2, hconst.symm⟩
end GlobalTheory.Jet.Coef
