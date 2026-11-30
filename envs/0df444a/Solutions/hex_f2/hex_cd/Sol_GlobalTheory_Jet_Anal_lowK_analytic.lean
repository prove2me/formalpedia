-- Prove2me | solution 1 for GlobalTheory.Jet.Anal.lowK_analytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:25:16.084701+00:00
-- url     : https://prove2.me/submissions/90aad252-9eef-42eb-b277-bf0fcd214e80

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_ec.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightLeOfMemWtSpan
import Definitions.hex_63.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotCdomAdd
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Definitions.hex_73.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeAnalytic
import Theorems.hex_8d.hex_5c.Thm_GlobalTheory_Jet_Anal_analytic_chain
import Theorems.hex_c9.hex_c1.Thm_GlobalTheory_Jet_Anal_cas_eigen
import Theorems.hex_0e.hex_a9.Thm_GlobalTheory_Jet_Anal_pow_growth
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_27.hex_a3.Thm_Formalism_REAL_expUJ
import Theorems.hex_78.hex_91.Thm_Formalism_REAL_taylorRadius
import Theorems.hex_50.hex_52.Thm_GlobalTheory_Jet_Coef_der_flow
import Theorems.hex_49.hex_19.Thm_GlobalTheory_Jet_KType_kType_iff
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Anal
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.Jet.Anal
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (V : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ V) (lam : Fin n → ℝ), IsURepOn (UJset ε) σ → IsDer ε σ V E → IsKTypeOf ε σ (lowK ε lam) (lowKSub ε lam σ) → lowKSub ε lam σ ≤ V → ∀ x ∈ lowKSub ε lam σ, ∀ X : Matrix (Fin n) (Fin n) ℂ, inG ε X → AnalyticOnNhd ℝ (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) x) Set.univ := by
  intro n ε H _ _ _ σ V E lam hσ hD hK hle x hx X hX
  obtain ⟨-, -, -, ⟨v0, hv0S, hv0, hv0w⟩, -⟩ := id hK
  have hv0V : v0 ∈ V := hle hv0S
  have hu0 : (⟨v0, hv0V⟩ : V) ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
  obtain ⟨huK, hspan, hfin⟩ := (GlobalTheory.Jet.KType.kType_iff n ε H σ V E hσ hD).2 (lowK ε lam) (lowKSub ε lam σ)
    ⟨v0, hv0V⟩ hK hle hv0S hu0 hv0w
  obtain ⟨c, hc⟩ := cas_eigen hσ hD hu0 huK hfin (fun S' h => by rw [hspan]; exact le_sSup h)
  obtain ⟨B, C, hB, hC, hgrow⟩ := pow_growth hD huK hfin hc X
  have hxV : x ∈ V := hle hx
  have hvmem : (⟨x, hxV⟩ : V) ∈ kSpan ε E ⟨v0, hv0V⟩ := by
    rw [← hspan] at hx
    obtain ⟨w, hw, hwx⟩ := hx
    exact (Subtype.ext hwx : w = ⟨x, hxV⟩) ▸ hw
  have hd : ∀ (k : ℕ) (t : ℝ),
      HasDerivAt (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) (((Coef.act E X ^ k) ⟨x, hxV⟩ : V) : H))
        (σ (NormedSpace.exp ((t : ℂ) • X)) (((Coef.act E X ^ (k + 1)) ⟨x, hxV⟩ : V) : H)) t := by
    intro k t
    rw [pow_succ', Module.End.mul_apply]
    exact Coef.der_flow hσ hD hX _ t
  have hM : ∀ (k : ℕ) (t : ℝ), ‖σ (NormedSpace.exp ((t : ℂ) • X)) (((Coef.act E X ^ k) ⟨x, hxV⟩ : V) : H)‖ ≤
      C ^ k * (B + k) ^ k * ‖(⟨x, hxV⟩ : V)‖ := by
    intro k t
    have hexp : NormedSpace.exp ((t : ℂ) • X) ∈ UJset ε := Formalism.REAL.expUJ n ε X hX t
    rw [hσ.2.1 _ hexp]
    exact hgrow _ hvmem k
  have hr : 0 < 1 / (C * Real.exp 1 + 1) := by positivity
  have hCr : C * (1 / (C * Real.exp 1 + 1)) * Real.exp 1 < 1 := by
    have hpos : 0 < C * Real.exp 1 + 1 := by positivity
    rw [show C * (1 / (C * Real.exp 1 + 1)) * Real.exp 1 = C * Real.exp 1 / (C * Real.exp 1 + 1) by ring,
      div_lt_one hpos]
    linarith
  have hsum := (Formalism.REAL.taylorRadius C B (1 / (C * Real.exp 1 + 1)) hC hB hr.le hCr).mul_right ‖(⟨x, hxV⟩ : V)‖
  have hs : Summable fun k : ℕ => (1 / (C * Real.exp 1 + 1)) ^ k * (C ^ k * (B + k) ^ k * ‖(⟨x, hxV⟩ : V)‖) /
      (k.factorial : ℝ) := by
    refine hsum.congr fun k => ?_
    rw [mul_pow]
    ring
  have h := analytic_chain (fun k t => σ (NormedSpace.exp ((t : ℂ) • X)) (((Coef.act E X ^ k) ⟨x, hxV⟩ : V) : H))
    (fun k => C ^ k * (B + k) ^ k * ‖(⟨x, hxV⟩ : V)‖) hd hM _ hr hs
  simpa using h
end GlobalTheory.Jet.Anal
