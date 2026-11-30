-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.tr_exists_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:22:46.124235+00:00
-- url     : https://prove2.me/submissions/32fea8e0-1dac-4bab-a52e-5e715cc5cac7

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_4d.hex_e7.Thm_Formalism_MainNotions_LiftingTheory_tr_Eat
import Theorems.hex_8b.hex_44.Thm_P2M_Formalism_MainNotions_LiftingTheory_tr__A_one_780e6fc60a63
import Theorems.hex_4f.hex_16.Thm_Formalism_MainNotions_LiftingTheory_tr_quot_mem
import Theorems.hex_b8.hex_90.Thm_P2M_Formalism_MainNotions_LiftingTheory_tr_unit_A__5a67dc30d8a3
import Theorems.hex_b1.hex_44.Thm_P2M_Formalism_MainNotions_LiftingTheory_tr____ne_469750bb9649
import Theorems.hex_f8.hex_23.Thm_Formalism_MainNotions_LiftingTheory_tr_qp_ne
import Theorems.hex_9a.hex_d2.Thm_P2M_Formalism_MainNotions_LiftingTheory_tr_const___d9f81d43970b
import Theorems.hex_46.hex_d0.Thm_Formalism_MainNotions_LiftingTheory_tr_split
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution [IsDomain O] (W : LocWach PD LL O v n) (h9 : UniformizerRingClause W) :
    ∃ Bs : Formalism.WachCohomologyFacts.Base O ↥W.AΔ, Bs.ℓ = PD.p ∧ (Bs.X : LetA O n) = W.π₀ ∧ Bs.φ = trφ W := by
  have hπ : W.π₀ ∈ W.AΔ := h9.1
  obtain ⟨wφ, hwφ⟩ := h9.2.2.2.2.2.1
  obtain ⟨wγ, hwγ⟩ := h9.2.2.2.2.2.2.1
  rw [tr_Eat] at hwφ hwγ
  have hq : qp W ∈ W.AΔ := W.AΔ.add_mem hπ (natCast_mem _ _)
  have hwφm : (wφ : LetA O n) ∈ W.AΔ :=
    tr_quot_mem W (x := W.π₀ * qp W ^ (PD.p - 1)) (y := W.φA W.π₀)
      (W.AΔ.mul_mem hπ (W.AΔ.pow_mem hq _))
      (fun i => mul_ne_zero (tr_π₀_ne W h9 i) (pow_ne_zero _ (tr_qp_ne W h9 i)))
      (tr_φA_mem W hπ) (by rw [hwφ, mul_assoc])
  have hwγm : (wγ : LetA O n) ∈ W.AΔ :=
    tr_quot_mem W (x := W.π₀ * qp W) (y := W.γA W.gam W.π₀ - W.π₀)
      (W.AΔ.mul_mem hπ hq)
      (fun i => mul_ne_zero (tr_π₀_ne W h9 i) (tr_qp_ne W h9 i))
      (W.AΔ.sub_mem (tr_γA_mem W _ hπ) hπ) (by rw [hwγ, mul_assoc])
  refine ⟨{ ℓ := PD.p, hℓ := PD.hp, X := ⟨W.π₀, hπ⟩, u := ⟨wφ, hwφm⟩, c := ⟨wγ, hwγm⟩,
            φ := trφ W, γ := trγ W, hu := tr_unit_AΔ W wφ hwφm, hc := tr_unit_AΔ W wγ hwγm,
            comm := ?_, γ_bij := ⟨?_, ?_⟩, hφX := ?_, hγX := ?_, γ_modX := ?_ }, rfl, rfl, rfl⟩
  · intro a
    exact Subtype.ext (W.φA_γA W.gam a)
  · intro a b hab
    have h1 : W.γA W.gam a = W.γA W.gam b := congrArg Subtype.val hab
    have h2 := congrArg (W.γA W.gam⁻¹) h1
    rw [← tr_γA_mul, ← tr_γA_mul, inv_mul_cancel, tr_γA_one, tr_γA_one] at h2
    exact Subtype.ext h2
  · intro a
    refine ⟨⟨W.γA W.gam⁻¹ a, tr_γA_mem W _ a.2⟩, Subtype.ext ?_⟩
    change W.γA W.gam (W.γA W.gam⁻¹ a) = a
    rw [← tr_γA_mul, mul_inv_cancel, tr_γA_one]
  · apply Subtype.ext
    change W.φA W.π₀ = _
    rw [hwφ]
    simp [qp]
  · apply Subtype.ext
    change W.γA W.gam W.π₀ - W.π₀ = _
    rw [hwγ]
    simp [qp]
  · intro a
    obtain ⟨c, b, hb, hab⟩ := tr_split W h9 a.2
    have hγπ : W.γA W.gam W.π₀ = W.π₀ + wγ * W.π₀ * qp W := by rw [← hwγ]; ring
    refine Ideal.mem_span_singleton'.2
      ⟨⟨(1 + wγ * qp W) * W.γA W.gam b - b, W.AΔ.sub_mem (W.AΔ.mul_mem
        (W.AΔ.add_mem W.AΔ.one_mem (W.AΔ.mul_mem hwγm hq)) (tr_γA_mem W _ hb)) hb⟩, Subtype.ext ?_⟩
    change ((1 + wγ * qp W) * W.γA W.gam b - b) * W.π₀ = W.γA W.gam a - a
    rw [hab, map_add, map_mul, tr_const_γ, hγπ]
    ring
end Formalism.MainNotions.LiftingTheory
