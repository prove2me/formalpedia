-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.ja_restJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:58:17.608124+00:00
-- url     : https://prove2.me/submissions/86d475ce-e2d4-4142-87bb-666c09ef4b26

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_e3.hex_0c.Thm_Formalism_MainNotions_G_LatticeSystems_mna_finite
import Theorems.hex_0b.hex_b1.Thm_Formalism_MainNotions_G_LatticeSystems_ja_val
import Theorems.hex_b5.hex_cf.Thm_Formalism_MainNotions_G_LatticeSystems_ja_p_nonunit
import Theorems.hex_63.hex_81.Thm_Formalism_MainNotions_G_LatticeSystems_ja_MB_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (t : Fin G.P.nV → ℕ) (B : Finset (Fin G.P.nV)) (Dd : ℕ)
    (κ : Fin G.P.nV → ℝ) (v0 : Fin G.P.nV) (h2 : G.FinClasses) (hE : JEquiv G) (hD : JDelta G)
    (hL : JLocal G t B Dd κ) (hR : JRank G) (hκ : ∀ v ∈ B, 0 ≤ κ v) :
    ∃ C : Finset G.Fn, (↑C : Set G.Fn) ⊆ latSys G t (vertexLabel B) ∧
      (C.card : ℝ) ≤ (∏ v ∈ B, κ v) * (G.dna : ℝ) ∧
      ∀ x ∈ latSys G t (vertexLabel B), (p : G.O) ^ (Dd + 1) • x ∈
        (⨆ v ∈ B, Submodule.span G.O
          (G.yv v '' (latSys G t (Function.update (vertexLabel B) v Slot.ball) : Set G.Fn))) ⊔
          Submodule.span G.O (↑C : Set G.Fn) := by
  classical
  obtain ⟨dadd, dsmul, dmem, -, -, -, ⟨reps, hreps⟩, ddec⟩ := hD
  have hL' : ∀ r : G.comp × G.P.Tup, ∃ C : Finset G.P.Xsp, G.P.IsLatTup r.2 →
      ((↑C : Set G.P.Xsp) ⊆ sysOf G t (vertexLabel B) r.2 ∧
      (C.card : ℝ) ≤ (∏ v ∈ B, κ v) * ((∏ v, dimV G.Kf (G.P.lam0 v) : ℕ) : ℝ) ∧
      ∀ ξ ∈ sysOf G t (vertexLabel B) r.2, ∃ g c, (p : G.O) ^ Dd • ξ = g + c ∧
        delta G r.1 r.2 g ∈ JBof G t B ⊔ sc G ((p : G.O) ^ (Dd + 1)) (MBof G t B) ∧
        c ∈ Submodule.span G.O (↑C : Set G.P.Xsp)) := by
    intro r
    by_cases h : G.P.IsLatTup r.2
    · obtain ⟨C, hC⟩ := hL r.1 r.2 h
      exact ⟨C, fun _ => hC⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose Cr hCr using hL'
  let dl : ∀ r : G.comp × G.P.Tup, G.P.Xsp →ₗ[G.O] G.Fn := fun r =>
    { toFun := delta G r.1 r.2, map_add' := dadd r.1 r.2, map_smul' := dsmul r.1 r.2 }
  set C : Finset G.Fn := reps.biUnion fun r => (Cr r).image (delta G r.1 r.2) with hCdef
  have hCM : (↑C : Set G.Fn) ⊆ latSys G t (vertexLabel B) := by
    intro z hz
    rw [hCdef, Finset.mem_coe, Finset.mem_biUnion] at hz
    obtain ⟨r, hr, hz⟩ := hz
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hz
    exact dmem (sysOf G t (vertexLabel B)) (hE t _) r.1 r.2 (hreps.1 r hr) c ((hCr r (hreps.1 r hr)).1 hc)
  have hprod : 0 ≤ ∏ v ∈ B, κ v := Finset.prod_nonneg hκ
  have hcard : (C.card : ℝ) ≤ (∏ v ∈ B, κ v) * (G.dna : ℝ) := by
    have h1 : C.card ≤ ∑ r ∈ reps, (Cr r).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => Finset.card_image_le)
    calc (C.card : ℝ) ≤ ((∑ r ∈ reps, (Cr r).card : ℕ) : ℝ) := by exact_mod_cast h1
      _ = ∑ r ∈ reps, ((Cr r).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _r ∈ reps, (∏ v ∈ B, κ v) * ((∏ v, dimV G.Kf (G.P.lam0 v) : ℕ) : ℝ) :=
          Finset.sum_le_sum fun r hr => (hCr r (hreps.1 r hr)).2.1
      _ = (∏ v ∈ B, κ v) * ((reps.card * ∏ v, dimV G.Kf (G.P.lam0 v) : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
      _ ≤ (∏ v ∈ B, κ v) * (G.dna : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hR reps hreps) hprod
  refine ⟨C, hCM, hcard, ?_⟩
  set T : Submodule G.O G.Fn := JBof G t B ⊔ Submodule.span G.O (↑C : Set G.Fn) with hT
  have key : ∀ x ∈ MBof G t B, (p : G.O) ^ Dd • x ∈ T ⊔ sc G ((p : G.O) ^ (Dd + 1)) (MBof G t B) := by
    intro x hx
    have hdec := ddec reps hreps (sysOf G t (vertexLabel B)) x hx
    rw [hdec, Finset.smul_sum]
    refine Submodule.sum_mem _ fun r hr => ?_
    obtain ⟨g, c, hgc, hg, hc⟩ := (hCr r (hreps.1 r hr)).2.2 (x r.1 r.2)
      (ja_val G _ hx r.1 r.2 (hreps.1 r hr))
    rw [← dsmul, hgc, dadd]
    refine Submodule.add_mem _ ?_ ?_
    · exact (sup_le_sup_right le_sup_left _ : JBof G t B ⊔ _ ≤ T ⊔ _) hg
    · apply Submodule.mem_sup_left
      apply Submodule.mem_sup_right
      have h3 : dl r c ∈ (Submodule.span G.O (↑(Cr r) : Set G.P.Xsp)).map (dl r) :=
        Submodule.mem_map_of_mem hc
      rw [Submodule.map_span] at h3
      refine Submodule.span_mono ?_ h3
      rintro _ ⟨c', hc', rfl⟩
      rw [hCdef, Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨r, hr, Finset.mem_image_of_mem _ hc'⟩
  have hfin : Module.Finite G.O G.Mna := mna_finite G h2
  have hMBfg : (MBof G t B).FG :=
    (isNoetherian_submodule.mp (isNoetherian_of_fg_of_noetherian _ (Module.Finite.iff_fg.mp hfin)))
      _ (ja_MB_le G t B)
  have hNfg : (sc G ((p : G.O) ^ Dd) (MBof G t B)).FG := hMBfg.map _
  have hjac : Ideal.span {(p : G.O)} ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_singleton_le_iff_mem,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact ja_p_nonunit G v0
  have hle : sc G ((p : G.O) ^ Dd) (MBof G t B) ≤
      T ⊔ Ideal.span {(p : G.O)} • sc G ((p : G.O) ^ Dd) (MBof G t B) := by
    rintro _ ⟨x, hx, rfl⟩
    refine (sup_le_sup_left ?_ T : T ⊔ sc G ((p : G.O) ^ (Dd + 1)) (MBof G t B) ≤ _) (key x hx)
    rintro _ ⟨y, hy, rfl⟩
    have : (LinearMap.lsmul G.O G.Fn ((p : G.O) ^ (Dd + 1))) y = (p : G.O) • ((p : G.O) ^ Dd • y) := by
      simp only [LinearMap.lsmul_apply]
      rw [smul_smul, pow_succ']
    rw [this]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) ⟨y, hy, rfl⟩
  have hN := Submodule.le_of_le_smul_of_le_jacobson_bot hNfg hjac hle
  intro x hx
  have h5 : (p : G.O) ^ Dd • x ∈ T := hN ⟨x, hx, rfl⟩
  rw [pow_succ', mul_smul]
  exact T.smul_mem _ h5
end Formalism.MainNotions.G.LatticeSystems
