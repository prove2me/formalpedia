-- Prove2me | solution 1 for Formalism.L2.G.sec_mem_UPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:31:37.325138+00:00
-- url     : https://prove2.me/submissions/df7da5d3-dc90-4489-af2a-e9628ee869ed

import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Theorems.hex_ed.hex_06.Thm_Formalism_L2_G_sig_iE
import Theorems.hex_f7.hex_54.Thm_Formalism_L2_G_epsW_mul_incl
import Theorems.hex_5c.hex_ac.Thm_Formalism_L2_G_eps_smul_mapE
import Theorems.hex_98.hex_65.Thm_Formalism_L2_G_sec_val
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
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable (F : Type) [Field F] [NumberField F] (E : Type) [Field E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n] (w : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.G
theorem _root_.solution (σE : E →ₐ[F] E) (J : Matrix n n E) {X : GL n (E ⊗[F] w.adicCompletion F)}
    (hX : X ∈ UPts σE J (w.adicCompletion F)) : sec F E w X ∈ UPts σE J (FiniteAdeleRing (𝓞 F) F) := by
  have hX' : cT (sigR σE (w.adicCompletion F)) (X : Matrix n n (E ⊗[F] w.adicCompletion F)) *
      J.map (inclE (F := F) (w.adicCompletion F)) * (X : Matrix n n (E ⊗[F] w.adicCompletion F)) =
      J.map (inclE (F := F) (w.adicCompletion F)) := hX
  show cT (sigR σE (FiniteAdeleRing (𝓞 F) F)) (sec F E w X : Matrix n n _) *
      J.map (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) * (sec F E w X : Matrix n n _) =
      J.map (inclE (F := F) (FiniteAdeleRing (𝓞 F) F))
  have hσ : sigR σE (FiniteAdeleRing (𝓞 F) F) (epsW F E w) = epsW F E w := by
    rw [epsW, sig_iE, map_one]
  have hc : cT (sigR σE (FiniteAdeleRing (𝓞 F) F)) (sec F E w X : Matrix n n _) =
      (1 - epsW F E w) • 1 + mapE F E w (cT (sigR σE (w.adicCompletion F)) (X : Matrix n n _)) := by
    rw [sec_val]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [cT, mapE, hσ, sig_iE]
    · simp [cT, mapE, hσ, sig_iE, Matrix.one_apply_ne hab, Matrix.one_apply_ne (Ne.symm hab)]
  have hJ : epsW F E w • J.map (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) =
      mapE F E w (J.map (inclE (F := F) (w.adicCompletion F))) := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mapE, epsW_mul_incl]
  have hmid : ∀ Y Z : Matrix n n (E ⊗[F] w.adicCompletion F),
      mapE F E w Y * J.map (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) * mapE F E w Z =
        mapE F E w (Y * J.map (inclE (F := F) (w.adicCompletion F)) * Z) := by
    intro Y Z
    rw [mapE_mul, mapE_mul, ← hJ, Matrix.mul_smul, ← Matrix.smul_mul, eps_smul_mapE]
  rw [hc, sec_val]
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hmid, hX', ← hJ]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, compl_idem _ (epsW_idem F E w)]
  have h1 : (1 - epsW F E w) • (J.map (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) * mapE F E w (X : Matrix n n _)) = 0 := by
    rw [← Matrix.mul_smul, compl_smul_mapE, Matrix.mul_zero]
  have h2 : (1 - epsW F E w) • (mapE F E w (cT (sigR σE (w.adicCompletion F)) (X : Matrix n n _)) *
      J.map (inclE (F := F) (FiniteAdeleRing (𝓞 F) F))) = 0 := by
    rw [← Matrix.smul_mul, compl_smul_mapE, Matrix.zero_mul]
  rw [h1, h2, add_zero, zero_add, ← add_smul, sub_add_cancel, one_smul]
end Formalism.L2.G
