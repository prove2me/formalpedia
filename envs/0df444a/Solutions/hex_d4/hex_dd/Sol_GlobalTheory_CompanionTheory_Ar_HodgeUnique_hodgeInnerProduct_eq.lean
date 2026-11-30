-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeUnique.hodgeInnerProduct_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:51:08.733308+00:00
-- url     : https://prove2.me/submissions/933c0d42-2609-4399-b261-2f1870dbe01a

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_2e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AppellHumbertDataEqOfLbIsoPowPull
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_10.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfSumEmbeddingSmul
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_85.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ValAtLem
import Definitions.hex_a4.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackUnique
import Theorems.hex_b4.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUnique_eq_of_isDiff
import Theorems.hex_1d.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUnique_exists_linear_compare
import Theorems.hex_76.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUnique_lft_unique
import Theorems.hex_30.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUnique_isTangent_lft
import Theorems.hex_d3.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUnique_exists_map
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_76.hex_07.Thm_GlobalTheory_GenSpread_lbIso_pull_pull
import Theorems.hex_04.hex_b6.Thm_GlobalTheory_HomLinear_isDiff_comp
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9d.hex_5e.Thm_GlobalTheory_appellHumbert_data_eq_of_lbIso_pow_pull
import Theorems.hex_4b.hex_75.Thm_GlobalTheory_lbIso_lbPow
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeUnique
open GlobalTheory.TangentOrigin ReciprocityTheory.ChartRestriction.G.TB.ValAt
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {L : LB G.left} {z : Sp ℂ ⟶ X} {v w : epsAt z ⟶ G} {c c' : ℂ}
namespace GlobalTheory.CompanionTheory.Ar.HodgeUnique
theorem _root_.solution (h : HodgeIP G L z v w c) (h' : HodgeIP G L z v w c') : c = c' := by
  obtain ⟨hL, hv, hw, A, _, φ, g, u, Hm, χ, v₁, w₁, a, b, hp, hAH, e1, e2, da, db, rfl⟩ := h
  obtain ⟨-, -, -, A', _, φ', g', u', Hm', χ', v₂, w₂, a', b', hp', hAH', e1', e2', da', db', rfl⟩ := h'
  obtain ⟨f, _, hf⟩ := exists_map hp hp'
  obtain ⟨F, hF⟩ := exists_linear_compare u u' f
  have hΛ : ∀ l ∈ u'.Λ, F l ∈ u.Λ := fun l hl => (u.ker _).1 (by
    rw [hF, (u'.ker l).2 hl, MonObj.one_comp])
  have iso : LBIso (lbPow (L.pull φ') 1) (lbPow ((L.pull φ).pull f.left) 1) :=
    GlobalTheory.lbIso_lbPow (GlobalTheory.GenSpread.lbIso_pull_pull hL f.left hf.symm) 1
  have hH := (GlobalTheory.appellHumbert_data_eq_of_lbIso_pow_pull A' A (L.pull φ') (L.pull φ) g' g u' u Hm' Hm χ' χ f F hΛ 1
    one_pos (pull_isLB hL φ') (pull_isLB hL φ) hAH' hAH hF iso).1
  have coord : ∀ {t : epsAt z ⟶ G} {x : epsR ℂ ⟶ A} {x' : epsR ℂ ⟶ A'} {d : Fin g → ℂ} {d' : Fin g' → ℂ},
      IsTanAt G z t → x.left ≫ φ = t.left → x'.left ≫ φ' = t.left → u.IsDiff d x → u'.IsDiff d' x' → F d' = d := by
    intro t x x' d d' ht ex ex' dd dd'
    have hx : IsTangent x := lft_unique hp ex ▸ isTangent_lft hp ht
    have hx' : IsTangent x' := lft_unique hp' ex' ▸ isTangent_lft hp' ht
    have e : x' ≫ f = x := Over.OverMorphism.ext (hp.1.hom_ext
      (by rw [Over.comp_left, Category.assoc, hf, ex', ex]) (by rw [Over.w, Over.w]))
    exact eq_of_isDiff u hx (e ▸ GlobalTheory.HomLinear.isDiff_comp u' u f F hF hx' dd') dd
  have key : hermForm Hm' b' a' = hermForm Hm b a := by
    rw [hH, coord hv e1 e1' da da', coord hw e2 e2' db db']
  exact (congrArg (fun t => (Real.pi : ℂ) * t) key).symm
end GlobalTheory.CompanionTheory.Ar.HodgeUnique
