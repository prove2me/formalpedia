-- Prove2me | solution 1 for GlobalTheory.IntegralDualSlope.coordDual_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:49:01.547981+00:00
-- url     : https://prove2.me/submissions/e0eb56ec-2928-4543-ad4e-b1d2a13d2283

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_54.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RatHermHermUnitAniso
import Definitions.hex_96.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLatticeCovolumeNonnegStatement
import Definitions.hex_0d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MuMaxNonposOfLcvNonneg
import Definitions.hex_56.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualFormInvMemSubfield
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InvMulVecStarMemDual
import Definitions.hex_d4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianSelfDualMaxSlope
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3d.hex_5f.Thm_Formalism_HN_DualPolygon_dualFrame_unit
import Theorems.hex_ca.hex_a4.Thm_Formalism_HN_DualPolygon_dualLat_fg
import Theorems.hex_81.hex_c6.Thm_Formalism_HN_DualPolygon_dual_ne_bot
import Theorems.hex_5d.hex_b7.Thm_Formalism_HN_rerealize
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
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
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.IntegralDualSlope
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.IntegralDualSlope
theorem _root_.solution [StarRing K] [IsTotallyComplex K] {n : ℕ} (hn : 0 < n)
    (M : Submodule (𝓞 K) (Fin n → K)) (hM : Submodule.IsLattice K M)
    (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ v, IsUnit (X v).det) :
    (coordDual M).FG ∧ coordDual M ≠ ⊥ ∧
      Formalism.HN.muMaxDef (Pi.basisFun K (Fin n)) (Formalism.HN.dualFrame X) (coordDual M) =
        Formalism.HN.muMaxDef (Pi.basisFun K (Fin n)).dualBasis (Formalism.HN.dualFrame X)
          (Formalism.HN.dualLat M) := by
  have hfg := Formalism.HN.DualPolygon.dualLat_fg M hM.span_eq_top
  have hinj : Function.Injective (Pi.basisFun K (Fin n)).dualBasis.equivFun.toLinearMap :=
    (Pi.basisFun K (Fin n)).dualBasis.equivFun.injective
  have hM0 : M ≠ ⊥ := by
    rintro rfl
    have h := hM.span_eq_top
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [Submodule.bot_coe, Submodule.span_zero_singleton] at h
    exact bot_ne_top h
  refine ⟨hfg.map _, fun h => ?_, ?_⟩
  · refine Formalism.HN.DualPolygon.dual_ne_bot (Pi.basisFun K (Fin n)) M hM.fg hM.span_eq_top hM0 ?_
    refine (Submodule.eq_bot_iff _).2 fun f hf => hinj ?_
    rw [map_zero]
    exact (Submodule.eq_bot_iff _).1 h _ (Submodule.mem_map_of_mem hf)
  · have hu := Formalism.HN.DualPolygon.dualFrame_unit X hX
    have := (Formalism.HN.rerealize K _ _ _ _ (Pi.basisFun K (Fin n)).dualBasis (Formalism.HN.dualFrame X)
      (Pi.basisFun K (Fin n)) (Formalism.HN.dualFrame X) _ hu hu hinj (fun v x => by
        unfold Formalism.HermitianLatticesTheory.normAt Formalism.HermitianLatticesTheory.fcoord Formalism.HermitianLatticesTheory.vecAt
        simp) _ hfg).2.2.2.1
    unfold Formalism.HN.muMaxDef coordDual
    rw [this]
end GlobalTheory.IntegralDualSlope
