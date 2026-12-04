-- Prove2me | Theorems.hex_14.hex_6f.Thm_GlobalTheory_ZM_LocalGraph_fibre_graph
-- name    : GlobalTheory.ZM.LocalGraph.fibre_graph
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:38:48.719619+00:00
-- url     : https://prove2.me/theorems/146f9f79-e9d2-5025-95aa-28b44cc17be9
-- title:
--   Local Graph: fibre graph
-- statement:
--   The Local Graph construction uses the fibre graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFamilyHomNearGoodPrimeOfGraphs.lean#L138-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFamilyHomNearGoodPrimeOfGraphs.lean#L138-L181

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapCompRingHomComp
import Definitions.hex_4a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SegreCoordinates
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsProjCoordRepresentationHomogeneousIdealFlaStatement
import Definitions.hex_54.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoOfProjectiveCoordinateRepresentation
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinateVectorExistsLocallyStatement
import Definitions.hex_a2.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSchemeMapOfProjectiveCoordinatesStatement
import Definitions.hex_ac.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjProperRelAmpleOfProjectiveCoordinateRep
import Definitions.hex_cf.hex_18.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjRepGraphSegreCoordinatesFibreStatement
import Definitions.hex_49.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAwayProjectiveFormsThroughPoints
import Definitions.hex_13.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoFibreOfPullback
import Definitions.hex_d0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFamilyHomNearGoodPrimeOfGraphs
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.LocalGraph
open GlobalTheory.ZM.SegreCoord GlobalTheory.AbLaw.Segre
variable {R σ₁ σ₂ : Type} [CommRing R] [Finite σ₁] [Finite σ₂] {Z₁ Z₂ : Over (Sp R)}
  {I₁ : Ideal (MvPolynomial σ₁ R)} {I₂ : Ideal (MvPolynomial σ₂ R)} {M₁ : LB Z₁.left} {M₂ : LB Z₂.left}
  {th₁ : σ₁ → M₁.Sec} {th₂ : σ₂ → M₂.Sec}

theorem GlobalTheory.ZM.LocalGraph.fibre_graph (h₁ : ProjRep I₁ Z₁.hom M₁ th₁) (h₂ : ProjRep I₂ Z₂.hom M₂ th₂)
    {P : Scheme.{0}} {p : P ⟶ Z₁.left} {q : P ⟶ Z₂.left} (sq : IsPullback p q Z₁.hom Z₂.hom)
    {S : Type} [CommRing S] (a : R →+* S) {J : Ideal (MvPolynomial (σ₁ × σ₂) S)} {Y : Scheme.{0}} {sY : Y ⟶ Sp S}
    {N : LB Y} {ty : σ₁ × σ₂ → N.Sec} (hY : ProjRep J sY N ty) (g : Y ⟶ P) (hg : g ≫ p ≫ Z₁.hom = sY ≫ spMap a)
    (hc : ∀ (T : Type) [CommRing T] (y : Sp T ⟶ Y) (v : σ₁ × σ₂ → T), SecCoord N ty y v →
      SecCoord (box p q M₁ M₂) (fun i : σ₁ × σ₂ => boxSec p q (th₁ i.1) (th₂ i.2)) (y ≫ g) v)
    {K : Type} [CommRing K] (x : R →+* K) (x' : S →+* K) (hx : x'.comp a = x) {W : Scheme.{0}} (s : W ⟶ Sp K)
    (a₁ : W ⟶ Z₁.left) (a₂ : W ⟶ Z₂.left) (pb : IsPullback a₁ s Z₁.hom (spMap x)) (e₂ : a₂ ≫ Z₂.hom = s ≫ spMap x)
    (hJ : ∀ (T : Type) [CommRing T] (β : K →+* T) (v : σ₁ × σ₂ → T), Ideal.span (Set.range v) = ⊤ →
      ((∀ F ∈ graphIdeal s M₁ th₁ a₁ M₂ th₂ a₂, MvPolynomial.eval₂ β v F = 0) ↔
        ∀ F ∈ J.map (MvPolynomial.map x'), MvPolynomial.eval₂ β v F = 0)) :
    ∃ e : W ⟶ Y, IsPullback e s sY (spMap x') ∧ e ≫ g ≫ p = a₁ ∧ e ≫ g ≫ q = a₂ := by sorry
