-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QredFlat.qred_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:27:00.970486+00:00
-- url     : https://prove2.me/submissions/a853a95d-42f7-488a-82cf-dce767888429

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlat
import Theorems.hex_46.hex_ce.Thm_GlobalTheory_CompanionTheory_QredFlat_mem_lp
import Theorems.hex_03.hex_11.Thm_GlobalTheory_CompanionTheory_QredFlat_exact_quo
import Theorems.hex_15.hex_11.Thm_GlobalTheory_CompanionTheory_QredFlat_cone_B_fst
import Theorems.hex_5b.hex_75.Thm_GlobalTheory_CompanionTheory_QredFlat_flat_cone
import Theorems.hex_06.hex_bd.Thm_GlobalTheory_CompanionTheory_QredFlat_cone_exact
import Theorems.hex_a8.hex_1c.Thm_GlobalTheory_CompanionTheory_QredFlat_prj_surj
import Theorems.hex_9b.hex_37.Thm_GlobalTheory_CompanionTheory_QredFlat_prj_zero
import Theorems.hex_0e.hex_12.Thm_GlobalTheory_CompanionTheory_QredFlat_redg_surj
import Theorems.hex_eb.hex_a3.Thm_GlobalTheory_CompanionTheory_QredFlat_redg_zero
import Theorems.hex_d9.hex_f6.Thm_GlobalTheory_CompanionTheory_QredFlat_flat_quo
import Theorems.hex_5c.hex_42.Thm_GlobalTheory_CompanionTheory_QredFlat_prj_B
import Theorems.hex_58.hex_a1.Thm_GlobalTheory_CompanionTheory_QredFlat_redg_B
import Theorems.hex_49.hex_d1.Thm_GlobalTheory_CompanionTheory_QredFlat_redg_shD
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_7d.hex_24.Thm_GlobalTheory_CompanionTheory_TensOne_hK
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QredFlat
variable {W : Type} [CommRing W]
namespace GlobalTheory.CompanionTheory.QredFlat
theorem _root_.solution : ∀ (W : Type) [CommRing W] (l : ℕ) (K L : Cx.{1} W) (m : ℕ)
    (f : Cx.Hom K (quo l L m) (RingHom.id W)), FlatL l m K → FlatL l (m + 1) L →
    (∀ j, Function.Bijective (f.mapH j)) →
    ∀ b (h : b ≤ m) j, Function.Bijective ((qred l f h).mapH j) := by
  intro W _ l K L m f hK hL hf b h j
  have E := exact_quo (cone f) l m (flat_cone f hK (flat_quo hL)) (cone_exact f hf)
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, fun u => ?_⟩
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨x, hx⟩ := prj_surj (l := l) K b j z.1
    have hz : (quo l K b).d j z.1 = 0 := z.2
    have hdx : K.d j x ∈ lpow (W := W) l (K.X (j + 1)) b :=
      (prj_zero K b _ _).1 (by rw [← (prj l K b).comm, hx]; exact hz)
    have hB : (qred l f h).f j z.1 ∈ (quo l L b).B j :=
      (Submodule.Quotient.mk_eq_zero (((quo l L b).B j).submoduleOf ((quo l L b).Z j))).1 hu
    rw [← hx] at hB
    obtain ⟨t, s, hts⟩ := redg_B L h j (f.f j x) hB
    obtain ⟨p, hp⟩ := mem_lp.1 hdx
    have hdc : (cone f).d j (x, t) ∈ lpow (W := W) l ((cone f).X (j + 1)) b :=
      mem_lp.2 ⟨(p, s), Prod.ext hp hts⟩
    obtain ⟨u1, v, hv, e⟩ := E j b h (x, t) hdc
    have e1 : x = ((l : W) ^ b) • u1.1 + v.1 := congrArg Prod.fst e
    refine (Submodule.Quotient.mk_eq_zero (((quo l K b).B j).submoduleOf ((quo l K b).Z j))).2 ?_
    change z.1 ∈ (quo l K b).B j
    have e2 : z.1 = (prj l K b).f j v.1 := by
      have e3 : (prj l K b).f j (((l : W) ^ b) • u1.1) = 0 := (prj_zero K b j _).2 ⟨u1.1, rfl⟩
      rw [← hx, e1, map_add, e3, zero_add]
    rw [e2]
    exact prj_B K b j _ (cone_B_fst f j v hv)
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨w, hw⟩ := redg_surj (l := l) L h j z.1
    have hz : (quo l L b).d j z.1 = 0 := z.2
    have hdw : (quo l L m).d j w ∈ lpow (W := W) l ((quo l L m).X (j + 1)) b :=
      (redg_zero L h _ _).1 (by rw [← (redg l L h).comm, hw]; exact hz)
    obtain ⟨p, hp⟩ := mem_lp.1 hdw
    have hdc : (cone f).d (j + 1) ((0, w) : K.X (j + 1) × Sh (quo l L m) (j + 1)) ∈
        lpow (W := W) l ((cone f).X (j + 1 + 1)) b := by
      refine mem_lp.2 ⟨(0, -p), Prod.ext ?_ ?_⟩
      · change ((l : W) ^ b) • (0 : K.X (j + 1 + 1)) = K.d (j + 1) 0
        rw [smul_zero, map_zero]
      · change ((l : W) ^ b) • (-p) = (f.f (j + 1) 0) - (quo l L m).d j w
        rw [smul_neg, hp, map_zero, zero_sub]
    obtain ⟨⟨u1, u2⟩, v, ⟨⟨g1, g2⟩, rfl⟩, e⟩ := E (j + 1) b h (0, w) hdc
    change (quo l L m).X j at u2
    have e1 : 0 = ((l : W) ^ b) • u1 + K.d j g1 := congrArg Prod.fst e
    have e2 : w = ((l : W) ^ b) • u2 + (f.f j g1 - sdL (quo l L m) j g2) := congrArg Prod.snd e
    have hc : (quo l K b).d j ((prj l K b).f j g1) = 0 := by
      rw [(prj l K b).comm]
      exact (prj_zero K b _ _).2 ⟨-u1, by
        change ((l : W) ^ b) • (-u1) = K.d j g1
        rw [smul_neg]
        exact neg_eq_of_add_eq_zero_right e1.symm⟩
    refine ⟨(quo l K b).cls _ hc, (Submodule.Quotient.eq (((quo l L b).B j).submoduleOf ((quo l L b).Z j))).2 ?_⟩
    change (qred l f h).f j ((prj l K b).f j g1) - z.1 ∈ (quo l L b).B j
    have e3 : (qred l f h).f j ((prj l K b).f j g1) - z.1 = (redg l L h).f j (sdL (quo l L m) j g2) := by
      have e4 : (redg l L h).f j (((l : W) ^ b) • u2) = 0 := (redg_zero L h j _).2 ⟨u2, rfl⟩
      have e5 : (qred l f h).f j ((prj l K b).f j g1) = (redg l L h).f j (f.f j g1) := rfl
      rw [← hw, e2, map_add, e4, zero_add, map_sub, e5]
      abel
    rw [e3]
    exact redg_shD L h j g2
end GlobalTheory.CompanionTheory.QredFlat
