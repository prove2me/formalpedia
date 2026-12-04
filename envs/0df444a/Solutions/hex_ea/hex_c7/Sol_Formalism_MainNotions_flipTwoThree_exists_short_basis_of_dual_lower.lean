-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.exists_short_basis_of_dual_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:04:22.275847+00:00
-- url     : https://prove2.me/submissions/1e65d1fc-4694-499d-9bd2-21bc1b4643ec

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_6b.hex_cb.Thm_Formalism_MainNotions_flipTwoThree_rational_transference_short_basis
import Theorems.hex_a3.hex_f5.Thm_Formalism_MainNotions_flipTwoThree_trace_star_eq_trace
import Theorems.hex_9f.hex_1a.Thm_Formalism_MainNotions_flipTwoThree_trace_pos_of_totally_positive
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_rank_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Module NumberField Formalism.BasicNotions
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (hT : PI.TransferenceMinima) (S : HSpace E)
    (hpos : ∀ (τ : E →+* ℂ) (x : S.V), x ≠ 0 → ∃ c : ℝ, 0 < c ∧ τ (S.hT x x) = (c : ℂ))
    (Y0 : AddSubgroup S.V) (hfg : (AddSubgroup.toIntSubmodule Y0).FG)
    (L : Submodule (𝓞 E) S.V) (hL : Submodule.IsLattice E L) (hint : ∀ x ∈ L, x ∈ Y0)
    (hrk : 0 < S.rank) (κ2 : ℝ) (hκ : 0 < κ2)
    (hlow : ∀ x : S.V, x ≠ 0 → (∀ y ∈ Y0, ∃ z : ℤ, Algebra.trace ℚ E (S.hT x y) = z) →
      κ2 ≤ ((Algebra.trace ℚ E (S.hT x x) : ℚ) : ℝ)) :
    ∃ y : Fin S.rank → S.V, (∀ a, y a ∈ Y0) ∧ LinearIndependent E y ∧
      ∀ a, ((Algebra.trace ℚ E (S.hT (y a) (y a)) : ℚ) : ℝ) ≤
        ((finrank ℚ E : ℝ) * (S.rank : ℝ)) ^ 2 / κ2 := by
  classical
  let _ : Module ℚ S.V := Module.compHom S.V (algebraMap ℚ E)
  have hsm : ∀ (q : ℚ) (v : S.V), q • v = (algebraMap ℚ E q) • v := fun _ _ => rfl
  have : IsScalarTower ℚ E S.V := ⟨fun q e v => by rw [hsm, Algebra.smul_def, mul_smul]⟩
  let B : S.V →ₗ[ℚ] S.V →ₗ[ℚ] ℚ := LinearMap.mk₂ ℚ (fun x y => Algebra.trace ℚ E (S.hT x y))
    (fun x x' y => by simp only [map_add, LinearMap.add_apply])
    (fun q x y => by
      rw [hsm, LinearMap.map_smulₛₗ, LinearMap.smul_apply, eq_ratCast, map_ratCast, smul_eq_mul,
        ← Rat.smul_def, map_smul])
    (fun x y y' => by simp only [map_add])
    (fun q x y => by
      rw [hsm, map_smul, eq_ratCast, smul_eq_mul, ← Rat.smul_def, map_smul])
  have hB : ∀ x y, B x y = Algebra.trace ℚ E (S.hT x y) := fun _ _ => rfl
  have hsymm : ∀ x y, B x y = B y x := by
    intro x y
    rw [hB, hB, ← S.herm.eq x y]
    exact (trace_star_eq_trace _).symm
  have hposB : ∀ x, x ≠ 0 → 0 < B x x := fun x hx => trace_pos_of_totally_positive _ (fun τ => hpos τ x hx)
  let Y : Submodule ℤ S.V := AddSubgroup.toIntSubmodule Y0
  have hspanL : Submodule.span ℚ (L : Set S.V) = ⊤ := by
    have hcl : ∀ (e : E) (v : S.V), v ∈ Submodule.span ℚ (L : Set S.V) →
        e • v ∈ Submodule.span ℚ (L : Set S.V) := by
      intro e v hv
      refine Submodule.span_induction (p := fun v _ => e • v ∈ Submodule.span ℚ (L : Set S.V)) ?_ ?_ ?_ ?_ hv
      · intro l hl
        rw [← (integralBasis E).sum_repr e, Finset.sum_smul]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [smul_assoc]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        rw [integralBasis_apply, algebraMap_smul]
        exact L.smul_mem _ hl
      · simp
      · intro a c _ _ ha hc
        rw [smul_add]
        exact add_mem ha hc
      · intro q a _ ha
        rw [smul_comm]
        exact Submodule.smul_mem _ _ ha
    rw [eq_top_iff]
    intro v _
    have hv : v ∈ Submodule.span E (L : Set S.V) := by rw [hL.span_eq_top]; trivial
    refine Submodule.span_induction (p := fun v _ => v ∈ Submodule.span ℚ (L : Set S.V)) ?_ ?_ ?_ ?_ hv
    · exact fun l hl => Submodule.subset_span hl
    · exact zero_mem _
    · exact fun a c _ _ ha hc => add_mem ha hc
    · exact fun e a _ ha => hcl e a ha
  have hYlat : Submodule.IsLattice ℚ Y :=
    ⟨hfg, top_le_iff.mp (hspanL ▸ Submodule.span_mono (fun l hl => hint l hl))⟩
  let b0 : Basis (Fin (finrank ℤ Y)) ℤ Y := Module.finBasis ℤ Y
  let b : Basis (Fin (finrank ℤ Y)) ℚ S.V := b0.extendOfIsLattice ℚ
  have hb : ∀ i, b i = (b0 i).val := fun i => Basis.extendOfIsLattice_apply ℚ b0 i
  have hdV : finrank ℚ S.V = finrank ℤ Y := by
    rw [finrank_eq_card_basis b]
    simp
  have hd : finrank ℤ Y = finrank ℚ E * S.rank := by
    rw [← hdV, ← S.rank_eq, finrank_mul_finrank]
  have hbY : Submodule.span ℤ (Set.range b) = Y := by
    have h1 : (b : Fin (finrank ℤ Y) → S.V) = Y.subtype ∘ b0 := funext hb
    rw [h1, Set.range_comp, Submodule.span_image, b0.span_eq, Submodule.map_subtype_top]
  have hκ2 : (Real.sqrt κ2) ^ 2 = κ2 := Real.sq_sqrt hκ.le
  have hd0 : 0 < finrank ℤ Y := by
    rw [hd]
    exact Nat.mul_pos finrank_pos hrk
  obtain ⟨y, hyY, hyli, hyB⟩ := rational_transference_short_basis hT hd0 B hsymm hposB b (Real.sqrt κ2)
    (Real.sqrt_pos.mpr hκ) (by
      intro x hx hz
      rw [hκ2]
      apply hlow x hx
      intro y hy
      have hy' : y ∈ Submodule.span ℤ (Set.range b) := by rw [hbY]; exact hy
      refine Submodule.span_induction (p := fun y _ => ∃ z : ℤ, Algebra.trace ℚ E (S.hT x y) = z) ?_ ?_ ?_ ?_ hy'
      · rintro _ ⟨i, rfl⟩
        exact hz i
      · exact ⟨0, by simp⟩
      · rintro a c _ _ ⟨z1, h1⟩ ⟨z2, h2⟩
        exact ⟨z1 + z2, by rw [map_add, map_add, h1, h2]; push_cast; rfl⟩
      · rintro k a _ ⟨z, h⟩
        exact ⟨k * z, by rw [map_zsmul, map_zsmul, h]; simp⟩)
  have : Module.Finite ℚ S.V := Module.Finite.of_basis b
  have : Nonempty (Fin (finrank ℤ Y)) := ⟨⟨0, hd0⟩⟩
  have hspanQ : Submodule.span ℚ (Set.range y) = ⊤ :=
    hyli.span_eq_top_of_card_eq_finrank (by rw [hdV]; simp)
  have hspanE : Submodule.span E (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have h1 : v ∈ Submodule.span ℚ (Set.range y) := by rw [hspanQ]; trivial
    exact Submodule.span_le_restrictScalars ℚ E _ h1
  obtain ⟨t, htsub, htspan, htli⟩ := exists_linearIndependent E (Set.range y)
  let bt : Basis t E S.V := Basis.mk htli (by rw [Subtype.range_coe, htspan, hspanE])
  have hcard : Nat.card t = S.rank := by rw [← finrank_eq_nat_card_basis bt, S.rank_eq]
  have : Finite t := ((Set.finite_range y).subset htsub).to_subtype
  let e : t ≃ Fin S.rank := Finite.equivFinOfCardEq hcard
  refine ⟨fun a => (e.symm a).1, fun a => ?_, htli.comp _ e.symm.injective, fun a => ?_⟩
  · obtain ⟨j, hj⟩ := htsub (e.symm a).2
    have h1 := hyY j
    rw [hbY, hj] at h1
    exact h1
  · obtain ⟨j, hj⟩ := htsub (e.symm a).2
    have h1 := hyB j
    rw [hj, hB, hκ2, hd] at h1
    refine h1.trans_eq ?_
    push_cast
    rfl
end Formalism.MainNotions.flipTwoThree
