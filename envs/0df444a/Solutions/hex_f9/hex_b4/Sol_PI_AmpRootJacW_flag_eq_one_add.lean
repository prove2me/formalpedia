-- Prove2me | solution 1 for PI.AmpRootJacW.flag_eq_one_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:14:45.503585+00:00
-- url     : https://prove2.me/submissions/6c6b6494-589a-4191-86b3-2d87ecb7c6f1

import Definitions.hex_11.hex_fd.Def_Formalism_PeriodIntegrals_AmpRoot
import Definitions.hex_89.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_SUpPowEqZero
import Definitions.hex_55.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_BlkLt
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
import Theorems.hex_b1.hex_b3.Thm_PI_AmpRootJacW_conj_back
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bb.hex_60.Thm_PI_AmpRootCommon_flagMat_lower
import Theorems.hex_e7.hex_3a.Thm_PI_AmpRootCommon_flag_offblock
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


section
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace PI.AmpRootJacW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
private theorem pv_lt_pv_of_lt_of_blockIdx_ne : ∀ (bs : List (ℂ × ℕ)) (i j : ℕ), i < j → blockIdx bs i ≠ blockIdx bs j →
    j < (bs.map Prod.snd).sum → pv bs i < pv bs j
  | [], i, j, _, _, h => by simp at h
  | (t, s) :: bs, i, j, hij, hb, h => by
    simp only [List.map_cons, List.sum_cons] at h
    by_cases hj : j < s
    · have hi : i < s := by omega
      simp only [blockIdx, hi, hj, ↓reduceIte] at hb
      exact absurd rfl hb
    · by_cases hi : i < s
      · simp only [pv, hi, hj, ↓reduceIte]
        omega
      · have hb' : blockIdx bs (i - s) ≠ blockIdx bs (j - s) := by
          intro he
          apply hb
          simp only [blockIdx, hi, hj, ↓reduceIte, he]
        have ih := pv_lt_pv_of_lt_of_blockIdx_ne bs (i - s) (j - s) (by omega) hb' (by omega)
        simp only [pv, hi, hj, ↓reduceIte]
        omega
end PI.AmpRootJacW
end
end

set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open PI PI.AmpRootJacW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
namespace PI.AmpRootJacW
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z')
    {g₀ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} {p : Point ℂ (r + 1)}
    (hg : g₀ ∈ UH (Hpk k r)) (hP : ZhatO k r z z' g₀ = ptMat p)
    {x : Mt k r} (hx : Matrix.of x ∈ Rset k r g₀) :
    flagMat k r z' (Matrix.of x) = 1 + vM (rootPat p) (rootCoords k r z' p x) := by
  have hN : Matrix.of x ∈ Nset k r := hx.1
  have ha : g₀ * Matrix.of x * g₀⁻¹ ∈ RStab k r g₀ := ⟨hx.2, by rw [conj_back hg]; exact hx.1⟩
  have hs : (p.1.map Prod.snd).sum = r + 1 := p.2.2
  ext i j
  simp only [Matrix.add_apply, vM]
  by_cases hm : (i, j) ∈ rootPat p
  · rw [dif_pos hm]
    have hij : i ≠ j := ne_of_lt ((mem_rootPat.mp hm).1)
    rw [Matrix.one_apply_ne hij, zero_add]
    rfl
  · rw [dif_neg hm, add_zero]
    by_cases hji : j ≤ i
    · rw [flagMat_lower hN i j hji, Matrix.one_apply]
    · have hij : i < j := not_le.mp hji
      have hb : blockIdx p.1 i.val ≠ blockIdx p.1 j.val := fun h => hm (mem_rootPat.mpr ⟨hij, h⟩)
      have hj2 := j.2
      have hlt : (ptσ p i).val < (ptσ p j).val :=
        pv_lt_pv_of_lt_of_blockIdx_ne p.1 _ _ hij hb (by omega)
      have h0 := (flag_offblock hz hz' hg hP ha i j hlt).1
      rw [conj_back hg] at h0
      rw [h0, Matrix.one_apply_ne (ne_of_lt hij)]
end PI.AmpRootJacW
