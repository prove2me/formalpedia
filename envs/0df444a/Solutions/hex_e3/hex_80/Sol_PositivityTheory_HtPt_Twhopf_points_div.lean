-- Prove2me | solution 1 for PositivityTheory.HtPt.Twhopf.points_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:32:34.031512+00:00
-- url     : https://prove2.me/submissions/09822487-116f-4ea0-a13e-c1bc39ec6c65

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_bd.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerMapLocallyQuasiFinite
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralNthRootTestModelPoint
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseChangeTestOfSurjectiveMulAbelianVariety
import Definitions.hex_9e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatOfQuasiFiniteOfFlatFibres
import Definitions.hex_7e.hex_b4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfDiv
import Theorems.hex_f1.hex_f2.Thm_PositivityTheory_HtPt_Twhopf_mul_flat
import Theorems.hex_71.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_BT_locallyQuasiFinite_pow_semiAbelian
import Theorems.hex_aa.hex_d4.Thm_GlobalTheory_Diag_surjective_mulN
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_de.hex_8a.Thm_GlobalTheory_ZJ_OmTest_comp_mulN
import Theorems.hex_2b.hex_f9.Thm_GlobalTheory_ZJ_OmTest_surjective_mulN
import Theorems.hex_c7.hex_19.Thm_GlobalTheory_exists_section_of_quasiFinite_flat
import Theorems.hex_12.hex_2e.Thm_GlobalTheory_grpObj_geometricallyIntegral_of_smooth
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twhopf
namespace PositivityTheory.HtPt.Twhopf
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] [IsAlgClosed (FractionRing V)] (S : Scheme.{0}) [IsLocallyNoetherian S] (G : Over S) [GrpObj G], IsSemiAbelian G → ∀ (x : Spec (CommRingCat.of V) ⟶ S) (N : ℕ), 1 ≤ N → ∀ c : Over.mk x ⟶ G, ∃ c' : Over.mk x ⟶ G, c' ^ N = c := by
  intro V _ _ _ _ S _ G _ hG x N hN c
  have := hG.comm
  have := hG.smooth
  have := hG.separated
  have := hG.quasiCompact
  have := hG.geomConnected
  have hi := GlobalTheory.grpObj_geometricallyIntegral_of_smooth _ G
  let φ : G ⟶ G := (𝟙 G) ^ N
  have hφ : mulN G N = φ := by
    have := GlobalTheory.ZJ.OmTest.comp_mulN (𝟙 G) N
    rwa [Category.id_comp] at this
  have hq : LocallyQuasiFinite φ.left := locallyQuasiFinite_pow_semiAbelian S G hG N hN
  have hf : Flat φ.left := mul_flat S G hG N hN
  have : LocallyOfFiniteType (φ.left ≫ G.hom) := by rw [Over.w]; infer_instance
  have : LocallyOfFiniteType φ.left := locallyOfFiniteType_of_comp _ G.hom
  have : QuasiCompact (φ.left ≫ G.hom) := by rw [Over.w]; infer_instance
  have : QuasiCompact φ.left := QuasiCompact.of_comp _ G.hom
  have : IsSeparated (φ.left ≫ G.hom) := by rw [Over.w]; infer_instance
  have : IsSeparated φ.left := IsSeparated.of_comp _ G.hom
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : LocallyOfFinitePresentation φ.left := inferInstance
  have ho : IsOpen (Set.range φ.left) := φ.left.isOpenMap.isOpen_range
  have hs : Function.Surjective φ.left := by
    have := GlobalTheory.ZJ.OmTest.surjective_mulN G N (by rw [hφ]; exact ho)
    rwa [hφ] at this
  obtain ⟨g, hg⟩ := hs (c.left (IsLocalRing.closedPoint V))
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := φ.left) (g := c.left) g
    (IsLocalRing.closedPoint V) hg
  obtain ⟨s, hs', -⟩ := GlobalTheory.exists_section_of_quasiFinite_flat V (FractionRing V) _
    (pullback.snd φ.left c.left) z hz
  have e : (s ≫ pullback.fst φ.left c.left) ≫ φ.left = c.left := by
    rw [Category.assoc, pullback.condition, reassoc_of% hs']
  refine ⟨Over.homMk (s ≫ pullback.fst φ.left c.left) ?_, ?_⟩
  · have h1 := Over.w φ
    have h2 := Over.w c
    rw [← h1, ← Category.assoc, e]
    exact h2
  · rw [← Category.comp_id (Over.homMk _ _), ← MonObj.comp_pow]
    exact Over.OverMorphism.ext e
end PositivityTheory.HtPt.Twhopf
