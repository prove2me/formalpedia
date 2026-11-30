-- Prove2me | solution 1 for GlobalTheory.Jet.Anal.cas_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:14:06.063262+00:00
-- url     : https://prove2.me/submissions/5deec7a8-adfd-4b0e-922b-1253c462817d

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
import Theorems.hex_c6.hex_ce.Thm_GlobalTheory_Jet_Anal_cas_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_6b.Thm_Formalism_REAL_casCentral
import Theorems.hex_60.hex_27.Thm_Formalism_REAL_compactSpan_isCompactInvariant
import Theorems.hex_f7.hex_60.Thm_Formalism_REAL_compactSpan_le_of_mem
import Theorems.hex_2f.hex_b6.Thm_Formalism_REAL_glRel_kRel
import Theorems.hex_34.hex_fa.Thm_Formalism_REAL_isUnitary_kUnit
import Theorems.hex_74.hex_29.Thm_Formalism_REAL_kHiUniq
import Theorems.hex_4d.hex_55.Thm_Formalism_REAL_mem_compactSpan_self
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
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDer ε σ V E) {μ : Fin n → ℝ} {u : V} (hu0 : u ≠ 0)
    (hu : KHighest ε E μ u) (hf : FiniteDimensional ℂ (kSpan ε E u))
    (hall : ∀ S, IsKTypeOf ε σ μ S → S ≤ (kSpan ε E u).map V.subtype) : ∃ c : ℝ, Cas E u = (c : ℂ) • u := by
  obtain ⟨hGl, hU, -, -⟩ := id hD
  have hcomm := (Formalism.REAL.casCentral (Module.End ℂ V) n ε E hGl).1
  have hKR : KRel ε E := glRel_kRel ε E hGl
  have hKU : KUnit ε E := isUnitary_kUnit ε E hU
  have hyc : ∀ a b w, E a b (Cas E w) = Cas E (E a b w) := fun a b w => by
    rw [← Module.End.mul_apply, ← hcomm a b, Module.End.mul_apply]
  have hyK : KHighest ε E μ (Cas E u) := by
    refine ⟨fun a => ?_, fun a b hab he => ?_⟩
    · rw [hyc, hu.1 a, map_smul]
    · rw [hyc, hu.2 a b hab he, map_zero]
  by_cases hy0 : Cas E u = 0
  · exact ⟨0, by rw [hy0]; simp⟩
  · have hle : kSpan ε E (Cas E u) ≤ (kSpan ε E u).map (Cas E) := by
      refine compactSpan_le_of_mem ε E ⟨u, mem_compactSpan_self ε E u, rfl⟩ ?_
      intro a b hab z hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨E a b w, compactSpan_isCompactInvariant ε E u a b hab w hw, (hyc a b w).symm⟩
    have hfy : FiniteDimensional ℂ (kSpan ε E (Cas E u)) := by
      haveI := hf
      exact Submodule.finiteDimensional_of_le hle
    have hT := (GlobalTheory.Jet.KType.kType_iff n ε H σ V E hσ hD).1 μ (Cas E u) hy0 hyK hfy
    have hymem : Cas E u ∈ kSpan ε E u := by
      obtain ⟨w, hw, hwy⟩ := hall _ hT ⟨Cas E u, mem_compactSpan_self ε E (Cas E u), rfl⟩
      exact (Subtype.ext hwy : w = Cas E u) ▸ hw
    rcases Formalism.REAL.kHiUniq V n ε E μ μ u (Cas E u) hKR hKU hu hymem hyK with h0 | ⟨-, c', hc'⟩
    · exact absurd h0 hy0
    · refine ⟨c'.re, ?_⟩
      have hre := cas_real hU hu0 hc'
      rw [hc', ← hre]
end GlobalTheory.Jet.Anal
