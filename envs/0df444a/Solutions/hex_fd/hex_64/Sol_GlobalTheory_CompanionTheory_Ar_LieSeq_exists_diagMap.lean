-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieSeq.exists_diagMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:56:27.262744+00:00
-- url     : https://prove2.me/submissions/26694d4f-cf5a-4f05-9469-69aadd3d9596

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_40.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QQuasiCompact
import Definitions.hex_0e.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermLieBasisStatement
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_ce.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFunctorialMap
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_91.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModelStatement
import Definitions.hex_f0.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothQ
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_4c.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_Torus2GammaBijective
import Definitions.hex_df.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLattice
import Theorems.hex_a4.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_chi_injective
import Theorems.hex_ac.hex_d7.Thm_GlobalTheory_Diag_chi_injective
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_4a.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_appTop_comp_apply
import Theorems.hex_b1.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_coord_comp
import Theorems.hex_d8.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_cr_iso_bij
import Theorems.hex_84.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_torusGamma_bijective
import Theorems.hex_fa.hex_5f.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_torusGamma_chi
import Theorems.hex_a1.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_torus_hom_coord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieSeq
variable {k : Type} [Field k] {Ch : Type} [AddCommGroup Ch]
open Rosenlicht GlobalTheory.Diag
namespace GlobalTheory.CompanionTheory.Ar.LieSeq
theorem _root_.solution [TwoUniqueSums Ch] (t : splitTorus (Sp k) Ch ⟶ splitTorus (Sp k) Ch) [IsMonHom t] :
    ∃ h : Ch →+ Ch, t = diagMap (Sp k) h := by
  have key : ∀ y, ∃ a, (coord t).hom (AddMonoidAlgebra.single y 1) = chi (S := Sp k) Ch a := by
    intro y
    obtain ⟨c, a, hc, e⟩ := torus_hom_coord k Ch t y
    refine ⟨a, ?_⟩
    let p : Over.mk (𝟙 (Sp k)) ⟶ splitTorus (Sp k) Ch := 1
    have hp : p ≫ t = p := by
      simp [p, MonObj.one_comp]
    have e1 : GlobalTheory.Diag.charVal (p ≫ t) y = (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom
        (p.left.appTop.hom ((coord t).hom (AddMonoidAlgebra.single y 1))) := by
      rw [GlobalTheory.Diag.charVal_eq_coord, coord_comp]; rfl
    rw [hp, GlobalTheory.Diag.charVal_one, e, map_mul, map_mul] at e1
    have e2 : (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom (p.left.appTop.hom (chi (S := Sp k) Ch a)) = 1 :=
      GlobalTheory.Diag.charVal_one (g := 𝟙 (Sp k)) a
    have e3 : p.left.appTop.hom ((splitTorus (Sp k) Ch).hom.appTop.hom c) = c := by
      have w := Over.w p
      simp only [Over.mk_hom] at w
      rw [← appTop_comp_apply, w]; rfl
    rw [e2, e3, _root_.mul_one] at e1
    have hc1 : c = 1 := (cr_iso_bij (Scheme.ΓSpecIso (CommRingCat.of k))).1 (by rw [← e1, map_one])
    rw [e, hc1, map_one, _root_.one_mul]
  choose h hh using key
  have hadd : ∀ y y', h (y + y') = h y + h y' := by
    intro y y'
    apply chi_injective (k := k)
    have hs : AddMonoidAlgebra.single (y + y') (1 : ZU) = AddMonoidAlgebra.single y 1 * AddMonoidAlgebra.single y' 1 := by
      rw [AddMonoidAlgebra.single_mul_single, _root_.mul_one]
    have h1 := hh (y + y')
    rw [hs, map_mul, hh, hh] at h1
    apply (torusGamma_bijective k Ch).1
    rw [← h1, map_mul, torusGamma_chi, torusGamma_chi, torusGamma_chi, AddMonoidAlgebra.single_mul_single, _root_.mul_one]
  refine ⟨AddMonoidHom.mk' h hadd, hom_ext fun y => ?_⟩
  rw [← Category.id_comp (diagMap (Sp k) _), coord_comp_diagMap_single, hh]
  rfl
end GlobalTheory.CompanionTheory.Ar.LieSeq
