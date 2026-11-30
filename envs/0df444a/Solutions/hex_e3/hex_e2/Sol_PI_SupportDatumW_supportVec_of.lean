-- Prove2me | solution 1 for PI.SupportDatumW.supportVec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:42:02.50213+00:00
-- url     : https://prove2.me/submissions/d17d1c93-6197-4a04-96ff-26d54ab51f78

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
import Definitions.hex_4f.hex_55.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocProdFormula
import Definitions.hex_e6.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_Development
import Theorems.hex_68.hex_1c.Thm_PI_SupportDatumW_ne_zero_of_finprod_ne_zero
import Theorems.hex_12.hex_78.Thm_PI_SupportDatumW_norm_conjF
import Theorems.hex_86.hex_da.Thm_PI_SupportDatumW_absNorm_eq_of_modK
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
open PI PI.SupportDatumW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.SupportDatumW
theorem _root_.solution (hL : LocStep) (hT : TopNe) (D : Formalism.BasicNotions.D7) : PI.SupportParts.SupportVec D := by
  intro δ M hA T T' w w' κ th hf hf' hB hB'
  have hk : kind w = κ := by
    by_contra hne
    exact hB (by simp [BBG, hne])
  have hk' : kind w' = κ := by
    by_contra hne
    exact hB' (by simp [BBG, hne])
  have hp : ∏ᶠ p, BBtop M δ T T' p w (th p) ≠ 0 := by
    intro h0
    exact hB (by simp [BBG, hk, h0])
  have hp' : ∏ᶠ p, BBtop M δ T T' p w' (th p) ≠ 0 := by
    intro h0
    exact hB' (by simp [BBG, hk', h0])
  have hkk : kind w = kind w' := hk.trans hk'.symm
  have hloc := fun p => hL D δ M p (hA p) T T' w w' hkk (th p)
    (ne_zero_of_finprod_ne_zero _ hf hp p) (ne_zero_of_finprod_ne_zero _ hf' hp' p)
  have hOK : ∀ p, (M p).OK := fun p => (hA p).1
  unfold PI.SupportParts.normG Gpt
  rcases hcase : kind w with _ | ζ
  · have h0 : Dmin w D.R.rS = 0 := by
      unfold kind at hcase
      by_contra hne
      simp [hne] at hcase
    have hcase' : kind w' = none := hkk ▸ hcase
    have h0' : Dmin w' D.R.rS = 0 := by
      unfold kind at hcase'
      by_contra hne
      simp [hne] at hcase'
    rw [h0, h0']
    have hn := absNorm_eq_of_modK D M hOK _ _ (hT D w) (hT D w') (fun p => (hloc p).1)
    simp only [mul_zero, map_zero, sub_zero, map_mul, abs_mul, norm_conjF, hn]
  · have hcase' : kind w' = some ζ := hkk ▸ hcase
    have hr : Dmin w D.R.rS ≠ 0 := by
      unfold kind at hcase
      by_contra hne
      simp [hne] at hcase
    have hr' : Dmin w' D.R.rS ≠ 0 := by
      unfold kind at hcase'
      by_contra hne
      simp [hne] at hcase'
    have hz : zetaOf w = ζ := by
      unfold kind at hcase
      simpa [hr] using hcase
    have hz' : zetaOf w' = ζ := by
      unfold kind at hcase'
      simpa [hr'] using hcase'
    have e1 : Dmin w (D.R.rS + 1) = ζ * Dmin w D.R.rS := by
      rw [← hz, zetaOf, div_mul_cancel₀ _ hr]
    have e1' : Dmin w' (D.R.rS + 1) = ζ * Dmin w' D.R.rS := by
      rw [← hz', zetaOf, div_mul_cancel₀ _ hr']
    have hn := absNorm_eq_of_modK D M hOK _ _ hr hr' (fun p => (hloc p).2)
    have g1 : ∀ x : D.host.E, ζ * x * D.conjF (ζ * x) - (T : D.host.E) * T' * (x * D.conjF x) =
        x * D.conjF x * (ζ * D.conjF ζ - (T : D.host.E) * T') := by
      intro x
      rw [map_mul]
      ring
    rw [e1, e1', g1, g1]
    simp only [map_mul, abs_mul, norm_conjF, hn]
end PI.SupportDatumW
