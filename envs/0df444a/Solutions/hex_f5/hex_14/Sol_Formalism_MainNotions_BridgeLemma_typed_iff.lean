-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.typed_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:41:13.127238+00:00
-- url     : https://prove2.me/submissions/c6517e8c-9db0-43a0-9d21-461572379df4

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Theorems.hex_84.hex_cf.Thm_Formalism_MainNotions_BridgeLemma_e_alg
import Theorems.hex_fa.hex_cc.Thm_Formalism_MainNotions_BridgeLemma_O_split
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
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Polynomial
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)
variable {ell : ℕ} (sg : SplitAt A.Fp A.Ep A.cj ell)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (s : ℕ) (X : A.Ep) :
    sg.e (sg.e.symm ((sg.e X).1, (-1) ^ s * (sg.e X).2) * algebraMap A.Fp A.Ep ((sg.q : A.Fp)⁻¹)) ∈
        Formalism.FourierDecayAlt.I.orderR (𝒪[A.Fp]) (sg.q : A.Fp) ↔
      algebraMap A.Fp A.Ep ((sg.q : A.Fp)⁻¹) * X ∈ A.O ∧
        algebraMap A.Fp A.Ep (((sg.q : A.Fp) ^ 2)⁻¹) * (X - (-1) ^ s * A.cj X) ∈ A.O := by
  have hq0 : (sg.q : A.Fp) ≠ 0 := fun h0 => sg.q_irr.ne_zero (by
    first
    | exact Subtype.ext h0
    | exact_mod_cast h0
    | simpa using h0)
  have hS : ((-1 : A.Fp) ^ s) * (-1) ^ s = 1 := by
    rw [← mul_pow]
    norm_num
  have hsO : ((-1 : A.Fp) ^ s) ∈ 𝒪[A.Fp] := pow_mem (neg_mem (one_mem _)) s
  have hq1 : (sg.q : A.Fp) * ((sg.q : A.Fp) ^ 2)⁻¹ = (sg.q : A.Fp)⁻¹ := by
    rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
  have hD : ∀ a b : A.Fp, a * (sg.q : A.Fp)⁻¹ - (-1) ^ s * b * (sg.q : A.Fp)⁻¹ =
      (sg.q : A.Fp) * (((sg.q : A.Fp) ^ 2)⁻¹ * (a - (-1) ^ s * b)) := by
    intro a b
    linear_combination (-(a - (-1) ^ s * b)) * hq1
  have hD2 : ∀ a b : A.Fp, ((sg.q : A.Fp) ^ 2)⁻¹ * (b - (-1) ^ s * a) =
      -((-1) ^ s) * (((sg.q : A.Fp) ^ 2)⁻¹ * (a - (-1) ^ s * b)) := by
    intro a b
    linear_combination (-((sg.q : A.Fp) ^ 2)⁻¹ * b) * hS
  have e1 : sg.e (sg.e.symm ((sg.e X).1, (-1) ^ s * (sg.e X).2) * algebraMap A.Fp A.Ep ((sg.q : A.Fp)⁻¹)) =
      ((sg.e X).1 * (sg.q : A.Fp)⁻¹, (-1) ^ s * (sg.e X).2 * (sg.q : A.Fp)⁻¹) := by
    simp only [map_mul, AlgEquiv.apply_symm_apply, e_alg A sg]
    first
    | rfl
    | simp
  have e2 : sg.e (algebraMap A.Fp A.Ep ((sg.q : A.Fp)⁻¹) * X) =
      ((sg.q : A.Fp)⁻¹ * (sg.e X).1, (sg.q : A.Fp)⁻¹ * (sg.e X).2) := by
    simp only [map_mul, e_alg A sg]
    first
    | rfl
    | simp
  have e3 : sg.e (algebraMap A.Fp A.Ep (((sg.q : A.Fp) ^ 2)⁻¹) * (X - (-1) ^ s * A.cj X)) =
      (((sg.q : A.Fp) ^ 2)⁻¹ * ((sg.e X).1 - (-1) ^ s * (sg.e X).2),
        ((sg.q : A.Fp) ^ 2)⁻¹ * ((sg.e X).2 - (-1) ^ s * (sg.e X).1)) := by
    simp only [map_mul, map_sub, map_pow, map_neg, map_one, e_alg A sg, sg.e_cj]
    ext <;> simp
  rw [O_split A sg, O_split A sg, e1, e2, e3]
  simp only [Formalism.FourierDecayAlt.I.orderR, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, t, ht, hteq⟩
    have htD : t = ((sg.q : A.Fp) ^ 2)⁻¹ * ((sg.e X).1 - (-1) ^ s * (sg.e X).2) :=
      mul_left_cancel₀ hq0 (hteq.symm.trans (hD _ _))
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [mul_comm]
      exact h1
    · have h3 := mul_mem hsO h2
      rw [show (-1 : A.Fp) ^ s * ((-1) ^ s * (sg.e X).2 * (sg.q : A.Fp)⁻¹) =
        (-1) ^ s * (-1) ^ s * ((sg.q : A.Fp)⁻¹ * (sg.e X).2) by ring, hS, one_mul] at h3
      exact h3
    · rw [← htD]
      exact ht
    · rw [hD2, ← htD]
      exact mul_mem (neg_mem hsO) ht
  · rintro ⟨⟨r1, r2⟩, r3, r4⟩
    refine ⟨?_, ?_, _, r3, hD _ _⟩
    · rw [mul_comm]
      exact r1
    · rw [show (-1 : A.Fp) ^ s * (sg.e X).2 * (sg.q : A.Fp)⁻¹ = (-1) ^ s * ((sg.q : A.Fp)⁻¹ * (sg.e X).2) by ring]
      exact mul_mem hsO r2
end Formalism.MainNotions.BridgeLemma
