-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.rowAct_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:20:02.344847+00:00
-- url     : https://prove2.me/submissions/7791120c-73fc-44dc-996e-b650f3303118

import Definitions.hex_ec.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudADef
import Definitions.hex_17.hex_50.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIso
import Definitions.hex_15.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsTwoWeightIff
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_be.hex_cf.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDrowLemmas
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {k : ℕ} (c : K) (f : MvPolynomial (Fin (k + 1) × Fin (k + 1)) K) (d : ℕ) (h : Row0 f d) :
    rowAct K (lb_D (k + 1) 1 c) f = (c⁻¹) ^ d • f := by
  have hX : ∀ v : Fin (k + 1) × Fin (k + 1),
      (∑ b : Fin (k + 1), C (lb_D (k + 1) 1 c v.1 b) * X (b, v.2) : MvPolynomial (Fin (k + 1) × Fin (k + 1)) K)
        = C (if v.1 = 0 then c⁻¹ else 1) * X v := by
    intro v
    rw [Finset.sum_eq_single v.1]
    · simp [lb_D, Fin.val_eq_zero_iff]
    · intro b _ hb
      simp [lb_D, Matrix.diagonal_apply_ne _ (Ne.symm hb)]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  have hP : ∀ u : Fin (k + 1) × Fin (k + 1) →₀ ℕ,
      (∏ v : Fin (k + 1) × Fin (k + 1), (if v.1 = 0 then c⁻¹ else 1) ^ (u v)) = (c⁻¹) ^ rowDeg u 0 := by
    intro u
    rw [Fintype.prod_prod_type, Finset.prod_eq_single (0 : Fin (k + 1))]
    · simp [rowDeg, Finset.prod_pow_eq_pow_sum]
    · intro a _ ha
      simp [ha]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  have hmono : ∀ (u : Fin (k + 1) × Fin (k + 1) →₀ ℕ) (a : K),
      rowAct K (lb_D (k + 1) 1 c) (monomial u a) = (c⁻¹) ^ rowDeg u 0 • monomial u a := by
    intro u a
    simp only [rowAct, aeval_monomial, hX, algebraMap_eq]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [mul_pow, Finset.prod_mul_distrib]
    rw [show (∏ v : Fin (k + 1) × Fin (k + 1), (C (if v.1 = 0 then c⁻¹ else 1) : MvPolynomial (Fin (k + 1) × Fin (k + 1)) K) ^ (u v))
        = C (∏ v : Fin (k + 1) × Fin (k + 1), (if v.1 = 0 then c⁻¹ else 1) ^ (u v)) by
      rw [map_prod]
      exact Finset.prod_congr rfl (fun v _ => (map_pow C _ _).symm)]
    rw [hP, show (∏ v : Fin (k + 1) × Fin (k + 1), (X v : MvPolynomial (Fin (k + 1) × Fin (k + 1)) K) ^ (u v)) = monomial u 1 by
      rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]]
    rw [smul_monomial, C_mul_monomial, C_mul_monomial, smul_eq_mul]
    congr 1
    ring
  rw [f.as_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  rw [hmono, h u (mem_support_iff.mp hu)]
end Formalism.MainNotions.flipOneThree.Pf
