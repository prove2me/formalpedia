-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.coreT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:47:31.383009+00:00
-- url     : https://prove2.me/submissions/295ac264-3606-4709-9f63-cb90ece638a1

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
import Theorems.hex_10.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_monoN_eq
import Theorems.hex_06.hex_e2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_core
import Theorems.hex_56.hex_9f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_foldY_perm
import Theorems.hex_44.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_foldY_smul
import Theorems.hex_55.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_map_smul_id
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_bd.hex_d5.Thm_Formalism_MainNotions_G_LatticeSystems_sat_clause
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
open scoped BigOperators Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (G : GAtP p) {T : Type} [DecidableEq T] [Nonempty T] (vOf : T → Fin G.P.nV)
    (VVp : Finset T) (e m Dd cStar : ℕ) (tN SN : T → ℕ) (kap : T → ℝ) (Vr : Submodule G.O G.Fn)
    (hs1 : G.Mna.map (((p : G.O) ^ e) • LinearMap.id) ≤ G.M) (hs2 : G.M ≤ G.Mna)
    (h9 : Formalism.MainNotions.SelectionLemmas.Conclusion1 D G) (h12a : ∀ v, ∀ F ∈ G.Mna, G.yv v F ∈ G.Mna)
    (h12b : ∀ v, ∀ F ∈ G.M, G.yv v F ∈ G.M) (h13 : G.FinClasses)
    (hm : 1 ≤ m) (hinj : Set.InjOn vOf (VVp : Set T))
    (hLP : ∀ t0 ∈ VVp, LPprime (W := G.P.W (vOf t0)) (Qq := G.P.Qq (vOf t0)) (O := G.O) (Kf := G.Kf) p
      (G.P.n' (vOf t0)) (G.P.ι (vOf t0)) (G.P.σ (vOf t0)) G.P.w G.P.r (G.P.lam0 (vOf t0)) (tN t0) Dd (kap t0) cStar)
    (hsat : Formalism.MainNotions.SelectionLemmas.IsSaturatedIn (G.M ⊓ Vr) G.M) (hSig : (m : ℝ) * ∑ t0 ∈ VVp, kap t0 ≤ 1 / 2)
    (τ : ℕ) (hτ : τ = e + ∑ t0 ∈ VVp, m * (tN t0 + Dd + 1))
    (NPf : Submodule G.O G.Fn)
    (hNPf : NPf = Submodule.span G.O {F' | ∃ VV' ⊆ VVp, ∃ F ∈ G.M,
      F' = foldY G m (VV'.toList.map vOf) (((p : G.O) ^ (∑ t0 ∈ VVp \ VV', SN t0)) • F)}) :
    NPf ⊓ G.M.map (((p : G.O) ^ τ) • LinearMap.id) ⊓ Vr ≤ (G.M ⊓ Vr).map (((p : G.O) ^ τ) • LinearMap.id) ∧
    ∃ l : ℕ, Module.length G.O (↥(G.M ⊓ Vr) ⧸
        (NPf ⊓ G.M.map (((p : G.O) ^ τ) • LinearMap.id) ⊓ Vr).comap (G.M ⊓ Vr).subtype) = l ∧
      (l : ℝ) ≤ ((Module.length G.O (G.O ⧸ Ideal.span {(p : G.O)})).toNat : ℝ) *
        ((G.d : ℝ) * ((τ : ℝ) + 2 * ((VVp.sup SN : ℕ) : ℝ) * ((m : ℝ) * ∑ t0 ∈ VVp, kap t0))) := by
  classical
  obtain ⟨tt⟩ := ‹Nonempty T›
  have v0 : Fin G.P.nV := vOf tt
  let g : Fin G.P.nV → T := Function.invFunOn vOf (VVp : Set T)
  have hg : ∀ t0 ∈ VVp, g (vOf t0) = t0 := fun t0 h => hinj.leftInvOn_invFunOn h
  have hsumN : ∀ f : T → ℕ, ∑ v ∈ VVp.image vOf, f (g v) = ∑ t0 ∈ VVp, f t0 := by
    intro f
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl (fun t0 h => by rw [hg t0 h])
  have hsumR : ∀ f : T → ℝ, ∑ v ∈ VVp.image vOf, f (g v) = ∑ t0 ∈ VVp, f t0 := by
    intro f
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl (fun t0 h => by rw [hg t0 h])
  have htau : e + tau (VVp.image vOf) m Dd (fun v => tN (g v)) = τ := by
    rw [hτ]
    unfold tau
    rw [hsumN (fun t0 => m * (tN t0 + Dd + 1))]
  obtain ⟨-, ℓ, hℓ, hb⟩ := core D G v0 e hs1 hs2 h9 h12a h12b h13 (VVp.image vOf) (fun v => tN (g v))
    (fun v => SN (g v)) Dd cStar (VVp.sup SN) m (fun v => kap (g v)) Vr hm
    (by
      intro v hv
      obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.1 hv
      rw [hg t0 ht0]
      exact Finset.le_sup (f := SN) ht0)
    (by
      intro v hv
      obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.1 hv
      rw [hg t0 ht0]
      exact hLP t0 ht0)
    hsat (by rw [hsumR kap]; exact hSig)
  rw [htau, hsumR kap] at hb
  rw [htau] at hℓ
  rw [map_smul_id, map_smul_id]
  refine ⟨?_, ?_⟩
  · intro x hx
    refine sat_clause _ NPf G.M (G.M ⊓ Vr) hsat ⟨hx.1, ?_, hx.2⟩
    exact Submodule.smul_le_right hx.1.2
  · have hle : prodIdeal G (VVp.image vOf) m (fun v => SN (g v)) G.M ≤ NPf := by
      rw [hNPf]
      refine Submodule.span_le.2 ?_
      intro y hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨B, hB, x, hx, rfl⟩ := hy
      have hB' : B ⊆ VVp.image vOf := Finset.mem_powerset.1 hB
      apply Submodule.subset_span
      refine ⟨VVp.filter (fun t0 => vOf t0 ∈ B), Finset.filter_subset _ _, x, hx, ?_⟩
      rw [monoN_eq, foldY_smul]
      congr 1
      · congr 1
        refine Finset.sum_nbij' g vOf ?_ ?_ ?_ ?_ ?_
        · intro v hv
          obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.1 hv
          obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.1 hv1
          rw [hg t0 ht0]
          refine Finset.mem_sdiff.2 ⟨ht0, fun h => hv2 (Finset.mem_filter.1 h).2⟩
        · intro t0 ht0
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ht0
          exact Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ h1, fun h => h2 (Finset.mem_filter.2 ⟨h1, h⟩)⟩
        · intro v hv
          obtain ⟨hv1, -⟩ := Finset.mem_sdiff.1 hv
          obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.1 hv1
          rw [hg t0 ht0]
        · intro t0 ht0
          exact hg t0 (Finset.mem_sdiff.1 ht0).1
        · intro v _
          rfl
      · refine foldY_perm G m ?_ x
        refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).2 ?_
        · refine List.Nodup.map_on ?_ (Finset.nodup_toList _)
          intro a ha b hb hab
          exact hinj (Finset.mem_filter.1 (Finset.mem_toList.1 ha)).1 (Finset.mem_filter.1 (Finset.mem_toList.1 hb)).1 hab
        · intro v
          rw [Finset.mem_sort, List.mem_map]
          constructor
          · intro hv
            obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.1 (hB' hv)
            exact ⟨t0, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨ht0, hv⟩), rfl⟩
          · rintro ⟨t0, ht0, rfl⟩
            exact (Finset.mem_filter.1 (Finset.mem_toList.1 ht0)).2
    have hle2 : Submodule.comap (G.M ⊓ Vr).subtype
        (prodIdeal G (VVp.image vOf) m (fun v => SN (g v)) G.M ⊓ (Ideal.span {(p : G.O) ^ τ}) • G.M ⊓ Vr) ≤
        Submodule.comap (G.M ⊓ Vr).subtype (NPf ⊓ (Ideal.span {(p : G.O) ^ τ}) • G.M ⊓ Vr) :=
      Submodule.comap_mono (inf_le_inf_right _ (inf_le_inf_right _ hle))
    have hlen := Module.length_le_of_surjective _ (Submodule.factor_surjective hle2)
    rw [hℓ] at hlen
    obtain ⟨ℓ', hℓ', hll⟩ := ENat.le_natCast_iff.1 hlen
    exact ⟨ℓ', hℓ', le_trans (by exact_mod_cast hll) hb⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
