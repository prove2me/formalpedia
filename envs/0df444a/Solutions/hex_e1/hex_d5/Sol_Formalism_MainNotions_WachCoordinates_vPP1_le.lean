-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.vPP1_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:19:54.676809+00:00
-- url     : https://prove2.me/submissions/139c4fa5-9c3a-4bb2-b5cc-15a0908edb24

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability
import Theorems.hex_bc.hex_d3.Thm_Formalism_MainNotions_WachCoordinates_exists_chi
import Theorems.hex_68.hex_28.Thm_Formalism_MainNotions_WachCoordinates_exists_eq_Ico_of_mem_windows
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4f.hex_94.Thm_Formalism_NOK_kapBound_proof
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_58.hex_33.Thm_Formalism_WindowSums_arc_KillerVal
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution (l : ℕ) (hl : l.Prime) (h2 : l ≠ 2) (ell g h : ℕ) (w₁ w₂ w₃ : Finset ℤ)
    (h₁ : w₁ ∈ wins g h) (h₂ : w₂ ∈ wins g h) (h₃ : w₃ ∈ wins g h) :
    (vPP1 l ell (w₁ ∪ w₂ ∪ w₃) : ℝ) ≤
      ell + 20 * g * (1 + ell) + 5 * (4 * g / ((l : ℝ) - 1) + Real.logb l (2 * h)) := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨χ, hχ⟩ := exists_chi l
  obtain ⟨a₁, k₁, rfl, ha₁, hk₁, hb₁⟩ := exists_eq_Ico_of_mem_windows h₁
  obtain ⟨a₂, k₂, rfl, ha₂, hk₂, hb₂⟩ := exists_eq_Ico_of_mem_windows h₂
  obtain ⟨a₃, k₃, rfl, ha₃, hk₃, hb₃⟩ := exists_eq_Ico_of_mem_windows h₃
  set JJ : Finset ℤ := Finset.Ico a₁ (a₁ + (k₁ : ℤ)) ∪ Finset.Ico a₂ (a₂ + (k₂ : ℤ)) ∪
    Finset.Ico a₃ (a₃ + (k₃ : ℤ)) with hJJ
  have hK := Formalism.NOK.kapBound_proof l h2 χ hχ ell g h ![a₁, a₂, a₃, a₁, a₁] JJ
    (by
      intro i hi
      rw [hJJ, Finset.mem_union, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico,
        Finset.mem_Ico] at hi
      rw [Finset.mem_biUnion]
      rcases hi with (hi | hi) | hi
      · exact ⟨0, Finset.mem_univ _, by
          simp only [Matrix.cons_val_zero, Finset.mem_Ico]; omega⟩
      · exact ⟨1, Finset.mem_univ _, by
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Finset.mem_Ico]; omega⟩
      · exact ⟨2, Finset.mem_univ _, by
          simp only [Matrix.cons_val, Finset.mem_Ico]; omega⟩)
    (by
      intro i hi
      rw [hJJ, Finset.mem_union, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico,
        Finset.mem_Ico] at hi
      rw [abs_le]
      omega)
  have hV := (Formalism.WindowSums.arc_KillerVal l h2 χ hχ ell JJ).2
  have hE : vPP1 l ell JJ = PadicInt.valuation ((Formalism.WindowSums.PP l χ ell JJ).eval 1) := by
    rw [hV]; unfold vPP1
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hE]
  exact hK.2
end Formalism.MainNotions.WachCoordinates
