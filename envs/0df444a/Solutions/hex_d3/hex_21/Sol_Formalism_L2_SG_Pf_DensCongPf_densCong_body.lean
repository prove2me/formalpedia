-- Prove2me | solution 1 for Formalism.L2.SG.Pf.DensCongPf.densCong_body
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:47:52.093664+00:00
-- url     : https://prove2.me/submissions/11107ac5-724f-49e3-a7fb-311a69e39a38

import Mathlib
import Definitions.hex_e4.hex_bc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LinQRawRange
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_71.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DensCongPf
import Theorems.hex_ce.hex_b7.Thm_Formalism_L2_SG_Pf_DensCongPf_act_act
import Theorems.hex_37.hex_d0.Thm_Formalism_L2_SG_Pf_DensCongPf_act_one
import Theorems.hex_78.hex_41.Thm_Formalism_L2_SG_Pf_DensCongPf_cong_act
import Theorems.hex_4b.hex_23.Thm_Formalism_L2_SG_Pf_DensCongPf_prim_act
import Theorems.hex_15.hex_8b.Thm_Formalism_L2_SG_Pf_DensCongPf_adj_mem
import Theorems.hex_21.hex_0f.Thm_Formalism_L2_SG_Pf_DensCongPf_psi_mk
import Theorems.hex_9b.hex_1f.Thm_Formalism_L2_SG_Pf_DensCongPf_psi_psi
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.DensCongPf
open Formalism.MainNotions.S ValuativeRel
open scoped Matrix
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V]
  (H : Loc.HermSp M V) {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Formalism.L2.SG.Pf.DensCongPf
theorem _root_.solution (ϖ : 𝒪[F]) (abelian₂ : Submodule M.L.O V) (G A : Matrix ι ι E)
    (hAO : ∀ i j, A i j ∈ M.L.O) (hAd : ∃ y ∈ M.L.O, A.det * y = 1) :
    H.dens ϖ abelian₂ ((A.map M.L.cj).transpose * G * A) = H.dens ϖ abelian₂ G := by
  obtain ⟨y, hy, hdy⟩ := hAd
  set B : Matrix ι ι E := y • A.adjugate with hB
  have hBO : ∀ i j, B i j ∈ M.L.O := fun i j => by
    rw [hB, Matrix.smul_apply, smul_eq_mul]; exact Subring.mul_mem _ hy (adj_mem A hAO i j)
  have hAB : A * B = 1 := by
    rw [hB, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, hdy, one_smul]
  have hBA : B * A = 1 := by
    rw [hB, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, hdy, one_smul]
  set c : E := algebraMap F E (ϖ : F)
  set S : Submodule M.L.O E := Submodule.span M.L.O {c}
  set G' := (A.map M.L.cj).transpose * G * A with hG'
  have hGback : (B.map M.L.cj).transpose * G' * B = G := by
    have e1 : (B.map M.L.cj).transpose * (A.map M.L.cj).transpose = 1 := by
      rw [← Matrix.transpose_mul]
      have : A.map M.L.cj * B.map M.L.cj = (A * B).map M.L.cj := by
        ext i j; simp [Matrix.mul_apply, map_sum]
      rw [this, hAB]
      ext i j; simp [Matrix.one_apply, eq_comm]
    rw [hG', ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.one_mul, Matrix.mul_assoc, hAB, Matrix.mul_one]
  have hset : cls H ϖ abelian₂ G' = psi H abelian₂ c A hAO '' cls H ϖ abelian₂ G := by
    ext x
    constructor
    · rintro ⟨⟨v', hP, hC⟩, rfl⟩
      refine ⟨fun a => Submodule.Quotient.mk (p := H.smulLat c abelian₂) (act B v' a),
        ⟨⟨act B v', prim_act H abelian₂ B A hBO hAO hBA hAB v' hP, ?_⟩, rfl⟩, ?_⟩
      · have := cong_act H S B G' hBO v' hC
        rwa [hGback] at this
      · show psi H abelian₂ c A hAO (fun a => Submodule.Quotient.mk (p := H.smulLat c abelian₂) (act B v' a)) = _
        rw [psi_mk, act_act, hBA, act_one]
    · rintro ⟨_, ⟨⟨v, hP, hC⟩, rfl⟩, rfl⟩
      refine ⟨⟨act A v, prim_act H abelian₂ A B hAO hBO hAB hBA v hP, cong_act H S A G hAO v hC⟩, ?_⟩
      exact (psi_mk H abelian₂ c A hAO v).symm
  have hinj : Function.Injective (psi H abelian₂ c A hAO) := fun x x' h => by
    rw [← psi_psi H abelian₂ c A B hAO hBO hAB x, ← psi_psi H abelian₂ c A B hAO hBO hAB x', h]
  have hcard : Nat.card (cls H ϖ abelian₂ G') = Nat.card (cls H ϖ abelian₂ G) := by
    rw [hset, Nat.card_image_of_injective hinj]
  unfold Loc.HermSp.dens
  exact congrArg (fun n : ℕ => (n : ℝ) / _) hcard
end Formalism.L2.SG.Pf.DensCongPf
