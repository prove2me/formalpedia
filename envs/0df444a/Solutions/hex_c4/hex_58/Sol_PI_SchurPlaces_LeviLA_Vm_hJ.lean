-- Prove2me | solution 1 for PI.SchurPlaces.LeviLA.Vm_hJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:55:50.975407+00:00
-- url     : https://prove2.me/submissions/a31672ab-dd06-436b-8247-7c623db872b5

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
import Theorems.hex_20.hex_e1.Thm_P2M_PI_SchurPlaces_LeviLA_hJ_sub_right__89ad2f9e72b6
import Theorems.hex_33.hex_a0.Thm_PI_SchurPlaces_LeviLA_hJ_smul_right
import Theorems.hex_34.hex_97.Thm_PI_SchurPlaces_LeviLA_hJ_smul_left
import Theorems.hex_da.hex_ff.Thm_PI_SchurPlaces_LeviLA_hJ_sum_right
import Theorems.hex_d5.hex_68.Thm_PI_SchurPlaces_LeviLA_hJ_sum_left
import Theorems.hex_0c.hex_38.Thm_PI_SchurPlaces_LeviLA_uu_on
import Theorems.hex_c8.hex_2b.Thm_PI_SchurPlaces_LeviLA_Vm_mulVec
import Theorems.hex_66.hex_3c.Thm_PI_SchurPlaces_LeviLA_hJ_orth
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
namespace PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
private theorem hJ_conj_lemma (x y : Fin n → ℂ) : star (hJ ε x y) = hJ ε y x := by
  unfold hJ Formalism.REAL.Jm
  simp only [Matrix.mulVec_diagonal, dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [mul_comm]
variable {r k : ℕ}
variable {ε} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ}
section U
variable (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)
variable {U}
end U
end PI.SchurPlaces.LeviLA
end
end

set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open PI PI.SchurPlaces PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r k : ℕ}
variable {ε} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ}
variable (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)
variable {U}
namespace PI.SchurPlaces.LeviLA
theorem _root_.solution (H : Frame ε e f z w) (hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * Formalism.REAL.Jm ε * U = Formalism.REAL.Jm ε)
    (hS : InS e z (U : Matrix (Fin n) (Fin n) ℂ)) (x y : Fin n → ℂ) :
    hJ ε (Vm (ε := ε) U w *ᵥ x) (Vm (ε := ε) U w *ᵥ y) = hJ ε x y := by
  have hww := H.ww
  have huu := uu_on H hU hS
  have hperp : ∀ v : Fin n → ℂ, ∀ c, hJ ε (w c) (v - ∑ b, hJ ε (w b) v • w b) = 0 := by
    intro v c
    rw [hJ_sub_right', hJ_sum_right]
    simp [hJ_smul_right, hww]
  have hperp' : ∀ v : Fin n → ℂ, ∀ c, hJ ε (v - ∑ b, hJ ε (w b) v • w b) (w c) = 0 := fun v c => by
    rw [← hJ_conj_lemma, hperp, star_zero]
  have hpu : ∀ v : Fin n → ℂ, ∀ c, hJ ε (v - ∑ b, hJ ε (w b) v • w b) (uu (ε := ε) U w c) = 0 :=
    fun v c => by
      simp only [uu, hJ_sum_right, hJ_smul_right, hperp', mul_zero, Finset.sum_const_zero]
  have hup : ∀ v : Fin n → ℂ, ∀ c, hJ ε (uu (ε := ε) U w c) (v - ∑ b, hJ ε (w b) v • w b) = 0 :=
    fun v c => by
      simp only [uu, hJ_sum_left, hJ_smul_left, hperp, mul_zero, Finset.sum_const_zero]
  have eV : ∀ v : Fin n → ℂ, Vm (ε := ε) U w *ᵥ v =
      (v - ∑ b, hJ ε (w b) v • w b) + ∑ b, hJ ε (w b) v • uu (ε := ε) U w b := fun v => by
    rw [Vm_mulVec]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  have ev : ∀ v : Fin n → ℂ, v = (v - ∑ b, hJ ε (w b) v • w b) + ∑ b, hJ ε (w b) v • w b :=
    fun v => by abel
  calc hJ ε (Vm (ε := ε) U w *ᵥ x) (Vm (ε := ε) U w *ᵥ y)
      = hJ ε (x - ∑ b, hJ ε (w b) x • w b) (y - ∑ b, hJ ε (w b) y • w b) +
          ∑ b, starRingEnd ℂ (hJ ε (w b) x) * hJ ε (w b) y := by
        rw [eV, eV]
        exact hJ_orth _ huu _ _ (hpu x) (hup y) _ _
    _ = hJ ε ((x - ∑ b, hJ ε (w b) x • w b) + ∑ b, hJ ε (w b) x • w b)
          ((y - ∑ b, hJ ε (w b) y • w b) + ∑ b, hJ ε (w b) y • w b) :=
        (hJ_orth _ hww _ _ (hperp' x) (hperp y) _ _).symm
    _ = hJ ε x y := by rw [← ev, ← ev]
end PI.SchurPlaces.LeviLA
