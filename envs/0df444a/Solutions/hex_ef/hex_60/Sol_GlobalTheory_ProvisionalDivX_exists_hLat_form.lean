-- Prove2me | solution 1 for GlobalTheory.ProvisionalDivX.exists_hLat_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:44:26.54595+00:00
-- url     : https://prove2.me/submissions/7f16a3b1-9ce2-42ad-8f49-d0bbd5470b85

import Mathlib
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_ab.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PointGlobalSectionsNeBot
import Definitions.hex_96.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalShimX
import Definitions.hex_bb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyRingHomComplexOfLeContinuum
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubRkOfPsiOfEqRkOfCEmb
import Definitions.hex_dd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFramesNormAtEqNorm
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Theorems.hex_28.hex_c4.Thm_GlobalTheory_ProvisionalDivX_formMap_injective
import Theorems.hex_92.hex_30.Thm_GlobalTheory_ProvisionalDivX_formMap_basisFun
import Theorems.hex_43.hex_2b.Thm_GlobalTheory_ProvisionalDivX_mem_range_formMap
import Theorems.hex_ae.hex_bf.Thm_GlobalTheory_ProvisionalDivX_span_eq_top_of_formMap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_4e.hex_a1.Thm_GlobalTheory_exists_frames_normAt_eq_norm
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
open Formalism.BasicNotions NumberField
noncomputable section
open GlobalTheory GlobalTheory.ProvisionalDivX
namespace GlobalTheory.ProvisionalDivX
theorem _root_.solution (K : Type) [Field K] [NumberField K] [StarRing K] (e : K →+* ℂ) (W : Type)
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (n : ℕ) (c : Module.Basis (Fin n) ℂ W)
    (gen : Finset W) (hspan : Submodule.span ℂ (gen : Set W) = ⊤)
    (hrat : ∀ v ∈ gen, ∀ i, c.repr v i ∈ Set.range e) :
    ∃ (H : HLat K) (j : H.V →ₛₗ[e] W), H.Good ∧
      (LinearIndependent ℂ (fun i => j (H.b i)) ∧
        Submodule.span ℂ (Set.range (fun i => j (H.b i))) = ⊤) ∧
      (∀ x, x ∈ H.L ↔ ∃ a : W → 𝓞 K, j x = ∑ v ∈ gen, e ((a v : 𝓞 K) : K) • v) ∧
      (∀ x ∈ gen, x ∈ Set.range j) ∧
      (∀ x, Formalism.HermitianLatticesTheory.cnorm (Formalism.HermitianLatticesTheory.fcoord H.b H.X (InfinitePlace.mk e) x) = ‖j x‖) := by
  classical
  obtain ⟨X, hX, hn⟩ := GlobalTheory.exists_frames_normAt_eq_norm K e W n c ⊥
  have hpre : ∀ v : W, ∃ x : Fin n → K, v ∈ gen → formMap e c x = v := by
    intro v
    by_cases hv : v ∈ gen
    · obtain ⟨x, hx⟩ := mem_range_formMap e c (hrat v hv)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose pre hpre using hpre
  have hb : (fun i => formMap e c (Pi.basisFun K (Fin n) i)) = c :=
    funext (formMap_basisFun e c)
  have hsum : ∀ a : W → 𝓞 K, formMap e c (∑ v ∈ gen, a v • pre v) =
      ∑ v ∈ gen, e ((a v : 𝓞 K) : K) • v := by
    intro a
    rw [map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [show a v • pre v = ((a v : 𝓞 K) : K) • pre v from rfl, LinearMap.map_smulₛₗ, hpre v hv]
  refine ⟨HLat.mk (Fin n → K) (Fin n) (Pi.basisFun K (Fin n)) X
    (Submodule.span (𝓞 K) (pre '' (gen : Set W))), formMap e c, ⟨hX, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, hn⟩
  · exact Submodule.fg_span (gen.finite_toSet.image pre)
  · apply span_eq_top_of_formMap e c
    rw [eq_top_iff, ← hspan]
    apply Submodule.span_mono
    intro v hv
    exact ⟨pre v, Submodule.subset_span ⟨v, hv, rfl⟩, hpre v hv⟩
  · show LinearIndependent ℂ (fun i => formMap e c (Pi.basisFun K (Fin n) i))
    rw [hb]; exact c.linearIndependent
  · show Submodule.span ℂ (Set.range (fun i => formMap e c (Pi.basisFun K (Fin n) i))) = ⊤
    rw [hb]; exact c.span_eq
  · intro (x : Fin n → K)
    show x ∈ Submodule.span (𝓞 K) (pre '' (gen : Set W)) ↔ ∃ a : W → 𝓞 K,
      formMap e c x = ∑ v ∈ gen, e ((a v : 𝓞 K) : K) • v
    constructor
    · intro hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨v, hv, rfl⟩ := hx
        refine ⟨fun w => if w = v then 1 else 0, ?_⟩
        rw [hpre v hv, Finset.sum_eq_single_of_mem v hv (fun w _ hw => by simp [hw])]
        simp
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨a + b, by simp [ha, hb, add_smul, Finset.sum_add_distrib]⟩
      | smul r x _ hx =>
        obtain ⟨a, ha⟩ := hx
        refine ⟨fun w => r * a w, ?_⟩
        rw [show r • x = (r : K) • x from rfl, LinearMap.map_smulₛₗ, ha, Finset.smul_sum]
        simp [mul_smul]
    · rintro ⟨a, ha⟩
      rw [← hsum a, (formMap_injective e c).eq_iff] at ha
      rw [ha]
      exact Submodule.sum_mem _ fun v hv =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩)
  · intro v hv
    exact ⟨pre v, hpre v hv⟩
end GlobalTheory.ProvisionalDivX
