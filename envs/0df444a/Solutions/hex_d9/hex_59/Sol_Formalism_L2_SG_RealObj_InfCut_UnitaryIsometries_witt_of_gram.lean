-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.witt_of_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:18:24.487737+00:00
-- url     : https://prove2.me/submissions/36f8c610-478a-4a56-a9ea-525960680f1d

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Theorems.hex_d8.hex_89.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_uMat_toUJ
import Theorems.hex_86.hex_82.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_witt_orth
import Theorems.hex_38.hex_d9.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_gram_isHermitian
import Theorems.hex_57.hex_e6.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_gram_comb
import Theorems.hex_7d.hex_40.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_recon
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
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
theorem _root_.solution {m : ℕ} (x y : Fin m → Fin n → ℂ) (hG : ∀ i j, hJ ε (x i) (x j) = hJ ε (y i) (y j))
    (hnd : (Matrix.of fun i j => hJ ε (x i) (x j)).det ≠ 0) :
    ∃ g : Formalism.REAL.UJ ε, ∀ i, Formalism.MainNotions.S.uMat g *ᵥ x i = y i := by
  have hH : (gram ε x).IsHermitian := gram_isHermitian ε x
  have hU1 : (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) * star (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) = 1 :=
    by
      first
        | exact Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
        | exact Matrix.mem_unitaryGroup_iff.1 hH.eigenvectorUnitary.2
  have hU2 : star (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) * (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) = 1 :=
    by
      first
        | exact Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
        | exact Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
  have hs := hH.spectral_theorem
  have hΛ : star (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) * gram ε x * (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) =
      Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    have e1 := congrArg (fun M => star (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) * M *
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)) hs
    simp only [Unitary.conjStarAlgAut_apply] at e1
    rw [e1]
    simp only [← Matrix.mul_assoc]
    rw [hU2, Matrix.one_mul, Matrix.mul_assoc, hU2, Matrix.mul_one]
  have hdet : (star (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) * gram ε x *
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (star (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)).det,
      mul_assoc, ← Matrix.det_mul, hU2, Matrix.det_one, mul_one]
    exact hnd
  rw [hΛ, Matrix.det_diagonal] at hdet
  have hgy : gram ε y = gram ε x := Matrix.ext fun i j => (hG i j).symm
  obtain ⟨g, hg, hgd⟩ := witt_orth ε
    (fun k => ∑ i, (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) i k • x i)
    (fun k => ∑ i, (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) i k • y i)
    (fun k l => by rw [gram_comb, gram_comb, hgy])
    (fun k l hkl => by rw [gram_comb, hΛ, Matrix.diagonal_apply_ne _ hkl])
    (fun k => by
      rw [gram_comb, hΛ, Matrix.diagonal_apply_eq]
      exact Finset.prod_ne_zero_iff.1 hdet k (Finset.mem_univ k))
  refine ⟨toUJ ε hg, fun i => ?_⟩
  rw [uMat_toUJ, ← recon x _ hU1 i, ← recon y _ hU1 i, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.mulVec_smul, hgd k]
end Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
