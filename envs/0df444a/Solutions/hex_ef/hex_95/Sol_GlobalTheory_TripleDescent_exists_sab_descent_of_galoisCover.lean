-- Prove2me | solution 1 for GlobalTheory.TripleDescent.exists_sab_descent_of_galoisCover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:29:12.886675+00:00
-- url     : https://prove2.me/submissions/a1c78085-f13b-42ba-9438-f65e48e3ee33

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_f5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearisation
import Definitions.hex_ed.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfSurjectiveAppTopOfSection
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverCompOfIsFiniteNoetherianBase
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GaloisCoverDescentAndCartesianSquares
import Definitions.hex_5d.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentLinearisedLineBundleGaloisCoverStatement
import Definitions.hex_16.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfRigidifiedFaithfullyFlatDescentStatement
import Definitions.hex_88.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProperAndExistsIsAmpleLB
import Definitions.hex_17.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeDescendsGaloisCoverStatement
import Definitions.hex_5c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleKTrivOfFiniteEtaleCover
import Definitions.hex_b0.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAbelianTripleDescentGaloisCover
import Theorems.hex_ad.hex_14.Thm_GlobalTheory_TripleDescent_exists_linearisation
import Theorems.hex_0c.hex_e3.Thm_GlobalTheory_TripleDescent_one_comm
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_TripleDescent_exists_oAct
import Theorems.hex_4d.hex_f8.Thm_GlobalTheory_TripleDescent_cls_cube
import Theorems.hex_1f.hex_eb.Thm_GlobalTheory_TripleDescent_theorem_of_cube_descends
import Theorems.hex_7a.hex_16.Thm_GlobalTheory_TripleDescent_cubeCls_adj
import Theorems.hex_c2.hex_e9.Thm_GlobalTheory_TripleDescent_pull_cubeCls_prim
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_8c.hex_b2.Thm_GlobalTheory_FinEt_IsSplitOfRank_etale
import Theorems.hex_f7.hex_ed.Thm_GlobalTheory_FreeQuotient_etale
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_91.hex_3f.Thm_GlobalTheory_PrimNorm_exists_primitive_normalisation
import Theorems.hex_89.hex_c5.Thm_GlobalTheory_RelAmpleQProj_isQProjOver_of_relAmple
import Theorems.hex_4b.hex_a4.Thm_GlobalTheory_RigidLinearisation_exists_linearisation
import Theorems.hex_e5.hex_57.Thm_GlobalTheory_T_exists_abelianScheme_descent_of_galoisCover
import Theorems.hex_e0.hex_a8.Thm_GlobalTheory_T_exists_descent_linearised_lineBundle_galoisCover
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_89.hex_46.Thm_GlobalTheory_ZM_galoisCover_descent
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_exists_sabMap_of_isProper_of_lbIso
import Theorems.hex_af.hex_98.Thm_GlobalTheory_isQProjOver_comp_of_isFinite_noetherian
import Theorems.hex_b0.hex_27.Thm_GlobalTheory_isSemiAbelian_of_isAbelianScheme
import Theorems.hex_0f.hex_5d.Thm_GlobalTheory_relAmple_kTriv_of_finite_etale_cover
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_0b.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_of_proper
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.TripleDescent
open GlobalTheory.CechPic
namespace GlobalTheory.TripleDescent
theorem _root_.solution : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (K : Type) [Field K] (X Y : Scheme.{0}) (π : X ⟶ Y) (sY : Y ⟶ Sp K) (Ga : Type) [Group Ga] (ρ : Ga → (X ⟶ X)) (t : SAB H X) (g : ℕ) (ν : ∀ a, SABMap t t (ρ a)), IsGaloisCover Ga ρ π → IsQProjOver sY → IsProper t.G.hom → SmoothOfRelativeDimension g t.G.hom → Out.RelAmple t.G t.PP.L → Out.KTriv t.G t.PP.L → (ν 1).φ = 𝟙 _ → (∀ a c, (ν (a * c)).φ = (ν a).φ ≫ (ν c).φ) → ∃ (t' : SAB H Y) (m : SABMap t t' π), (∀ a, (ν a).φ ≫ m.φ = m.φ) ∧ IsProper t'.G.hom ∧ Out.RelAmple t'.G t'.PP.L ∧ Out.KTriv t'.G t'.PP.L := by
  intro hL _ _ E _ _ _ H K _ X Y π sY Ga _ ρ t g ν hπ hq hp _ ha hk ν₁ νm
  have hG := hL.globalFns
  have := hπ.fin
  have := hπ.etale
  have := hπ.onto
  have : IsLocallyNoetherian Y := by
    obtain ⟨N, i, hi, -, rfl⟩ := hq
    have := isProper_str K N
    exact LocallyOfFiniteType.isLocallyNoetherian (i ≫ PSpace.str K N)
  have hB : IsAbelianScheme t.G := AbelianSchemeGerms.isAbelianScheme_of_proper _ t.semi
  obtain ⟨A, _, φ, hA, gp, hφ⟩ := T.exists_abelianScheme_descent_of_galoisCover K X Y π sY Ga ρ t.G (fun a => (ν a).φ) hπ
    (RelAmpleQProj.isQProjOver_of_relAmple K X (π ≫ sY) t.G t.PP.L
      (isQProjOver_comp_of_isFinite_noetherian K X Y π sY hπ.fin hq) t.PP.isLB ha) hB (fun a => (ν a).cart) ν₁ νm
  have := hA.comm
  have := hφ.fin
  have := hφ.etale
  have := hφ.onto
  have : Epi π := Flat.epi_of_flat_of_surjective _
  have : Epi φ := Flat.epi_of_flat_of_surjective _
  obtain ⟨act, hact⟩ := exists_oAct hL.rigidity hA gp t.act fun x => by
    obtain ⟨f, hf, -⟩ := (galoisCover_descent _ _ φ Ga _ hφ).1 _ ((t.act.act x).left ≫ φ) fun a => by
      have e : (t.act.act x).left ≫ (ν a).φ = (ν a).φ ≫ (t.act.act x).left := (ν a).act x
      rw [← Category.assoc, ← e, Category.assoc, hφ.inv a]
    exact ⟨f, hf.symm⟩
  obtain ⟨u, hu₁, hu₂⟩ := exists_linearisation t.PP.isLB t.G.hom (eSec t.G) (Over.w η[t.G]) (hG _ _ hB).2 ρ
    (fun a => (ν a).φ) hπ.mul νm (fun a => one_comm (ν a).cart) t.PP.rig t.PP.rigGen fun a => by
      obtain ⟨w, hw, -⟩ := (ν a).lin
      exact ⟨w, hw⟩
  obtain ⟨M, hM, iM⟩ := T.exists_descent_linearised_lineBundle_galoisCover _ _ φ Ga _ t.PP.L hφ t.PP.isLB u hu₁ hu₂
  have hc : pull φ (cls M hM) = cls t.PP.L t.PP.isLB := ((cls_eq_iff _ (pull_isLB hM φ)).2 iM).symm
  obtain ⟨PP, cub, sym, iso, -, prim, adj⟩ := PrimNorm.exists_primitive_normalisation hG E H Y A act M hA hM
    ((cls_eq_zero_iff (isLB_cube _ hM)).1 ((cls_cube _ hM).trans (theorem_of_cube_descends hG t hA gp _ hc)))
    fun a => (cls_eq_iff (isLB_cube _ hM) (isLB_cube _ hM)).1
      ((cls_cube _ hM).trans ((cubeCls_adj hG t hA gp _ hc act hact a).trans (cls_cube _ hM).symm))
  have iP : LBIso t.PP.L (PP.L.pull φ) := (cls_eq_iff t.PP.isLB (pull_isLB PP.isLB φ)).1
    ((pull_cubeCls_prim t gp _ hc act hact).symm.trans (congrArg (pull φ)
      ((cls_cube _ hM).symm.trans ((cls_eq_iff PP.isLB (isLB_cube _ hM)).2 iso).symm)))
  let t' : SAB H Y := ⟨A, isSemiAbelian_of_isAbelianScheme A hA, act, PP, cub, sym, adj, prim⟩
  obtain ⟨m, hm⟩ := exists_sabMap_of_isProper_of_lbIso hG E H Y X t' t π φ hA.proper gp iP hact
  obtain ⟨h₁, h₂⟩ := relAmple_kTriv_of_finite_etale_cover Y X π A t.G φ PP.L t.PP.L hπ.fin hπ.etale hπ.onto hA
    PP.isLB t.PP.isLB gp iP
  exact ⟨t', m, fun a => by rw [hm]; exact hφ.inv a, hA.proper, h₁ ha, h₂ hk⟩
end GlobalTheory.TripleDescent
