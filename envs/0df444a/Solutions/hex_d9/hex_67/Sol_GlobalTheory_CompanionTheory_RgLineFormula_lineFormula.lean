-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgLineFormula.lineFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:40:38.811544+00:00
-- url     : https://prove2.me/submissions/0fc74afc-e376-4011-a1aa-36b2362818fc

import Mathlib
import Definitions.hex_2c.hex_76.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_Fub2
import Definitions.hex_9e.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InitialStatement
import Definitions.hex_e8.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistence
import Definitions.hex_08.hex_39.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFormulaOfFubiniAndParabolic
import Theorems.hex_a4.hex_77.Thm_GlobalTheory_CompanionTheory_RgLineFormula_slab_formula
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5e.hex_9e.Thm_GlobalTheory_CompanionTheory_RgStart_measurable_modA
import Theorems.hex_0b.hex_9f.Thm_GlobalTheory_CompanionTheory_RgStart_modA_ne_zero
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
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
open MeasureTheory Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgLineFormula
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.FlagMeas Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.CompanionTheory.RgLineFormula
theorem _root_.solution : Fub2 → LineFacts → PSubEq → LineFormula := by
  intro hFub hLF hPS
  unfold LineFormula
  intro n ε A ν τ hA hν hτc hτ
  obtain ⟨μN, μM, hN, hM, hMae, hinvM, ⟨κ, hκ0, hκT, hG⟩, hpar⟩ := hFub n ε A hA
  obtain ⟨a, τ', hac, -, hau, hadd, hamem, hacomm, hmod, -⟩ := hLF n ε A hA
  obtain ⟨c, hc0, hcT, hc⟩ := hpar ν hν
  have hPS' := hPS n ε A hA
  change ℝ → ↥(ReciprocityTheory.ChartRestriction.DS.S7.UJ ε) at a
  change Measure ↥(ReciprocityTheory.ChartRestriction.DS.S7.UJ ε) at μN μM
  haveI : SFinite μN := hN
  haveI : SFinite μM := hM
  have hmulM : ∀ (x : ↥(ReciprocityTheory.ChartRestriction.DS.S7.UJ ε)) (t : ℝ),
      ReciprocityTheory.ChartRestriction.DS.S7.toM (x * a t) = ReciprocityTheory.ChartRestriction.DS.S7.toM x * CompanionTheory.RgExh.Dec.L.aT A t := by
    intro x t
    rw [CompanionTheory.RgExh.Dec.L.aT, ← hau t]
    rfl
  have h1N : (1 : ↥(Formalism.REAL.UJ ε)) ∈ GlobalTheory.FlagMeas.flagN ε (W A) := by
    simp only [GlobalTheory.FlagMeas.flagN, Set.mem_setOf_eq]
    constructor
    · intro i y _
      simp [Formalism.MainNotions.S.uMat]
    · intro y _
      simp [Formalism.MainNotions.S.uMat]
  have hat : ∀ t : ℝ, a t ∈ PSub ε A := fun t => (hPS' (a t)).mpr ⟨1, h1N, a t, hamem t, (one_mul _).symm⟩
  have htime : ∀ x ∈ PSub ε A, ∀ t : ℝ, τ (x * a t) = τ x + t := by
    intro x hx t
    exact hτ ⟨x, hx⟩ t ⟨x * a t, (PSub ε A).mul_mem hx (hat t)⟩ (hmulM x t)
  have hinv : ∀ t : ℝ, μM.map (· * a t) = μM :=
    fun t => hinvM (a t) (hamem t) (fun m hm => hacomm t m hm)
  have hS : ∀ᵐ m ∂μM, m ∈ GlobalTheory.FlagMeas.flagM ε (W A) := ae_iff.mpr hMae
  have hQ : MeasurableSet ((PSub ε A : Set ↥(ReciprocityTheory.ChartRestriction.DS.S7.UJ ε))) :=
    (GlobalTheory.CompanionTheory.ParabolicHaar.isClosed_pSub ε A).measurableSet
  refine ⟨κ * c⁻¹, mul_ne_zero hκ0 (ENNReal.inv_ne_zero.mpr hcT),
    ENNReal.mul_ne_top hκT (ENNReal.inv_ne_top.mpr hc0), fun F hFm hFK => ?_⟩
  have hK : ∀ g k : ↥(Formalism.REAL.UJ ε), k ∈ Formalism.REAL.KG ε →
      F (ReciprocityTheory.ChartRestriction.DS.S7.toM (g * k)) = F (ReciprocityTheory.ChartRestriction.DS.S7.toM g) :=
    fun g k hk => hFK g ⟨k, hk⟩
  have h1 := hG (fun g => F (ReciprocityTheory.ChartRestriction.DS.S7.toM g)) hFm hK
  have h2 := slab_formula (PSub ε A) hQ ν μN μM (GlobalTheory.FlagMeas.flagM ε (W A)) a (modA A) τ (rhoA A)
    hac.measurable (GlobalTheory.CompanionTheory.RgStart.measurable_modA A) hτc.measurable hadd hinv hmod
    (fun m hm => GlobalTheory.CompanionTheory.RgStart.modA_ne_zero A hm) hS htime c hc0 hc
    (fun g => F (ReciprocityTheory.ChartRestriction.DS.S7.toM g)) hFm
  have h3 : (∫⁻ x in {x : ↥(PSub ε A) | τ ↑x ∈ Set.Ico 0 1},
        (∫⁻ t : ℝ, F (ReciprocityTheory.ChartRestriction.DS.S7.toM (x : ↥(ReciprocityTheory.ChartRestriction.DS.S7.UJ ε)) * CompanionTheory.RgExh.Dec.L.aT A t) *
          ENNReal.ofReal (Real.exp (2 * rhoA A * t))) ∂ν)
      = ∫⁻ x in {x : ↥(PSub ε A) | τ ↑x ∈ Set.Ico 0 1},
        (∫⁻ t : ℝ, F (ReciprocityTheory.ChartRestriction.DS.S7.toM ((x : ↥(ReciprocityTheory.ChartRestriction.DS.S7.UJ ε)) * a t)) *
          ENNReal.ofReal (Real.exp (2 * rhoA A * t))) ∂ν := by
    simp only [hmulM]
  clear hpar hinvM hmod hacomm hamem hadd hau hPS' hτ hMae hinv hS htime hat h1N hmulM hK hQ hG
  refine h1.trans ?_
  rw [h3.trans h2, mul_assoc κ, ← mul_assoc c⁻¹, ENNReal.inv_mul_cancel hc0 hcT, one_mul]
  all_goals rfl
end GlobalTheory.CompanionTheory.RgLineFormula
