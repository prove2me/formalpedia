-- Prove2me | solution 1 for GlobalTheory.ProjFlat.chart_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:27:59.736165+00:00
-- url     : https://prove2.me/submissions/73e17186-3417-4e11-aec0-e473a43908b0

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsTwoPoints
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsProjCoordRepresentationHomogeneousIdealFla
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d3.hex_b2.Thm_GlobalTheory_ProjQuot_aeval_mem_formIdeal_iff
import Theorems.hex_c7.hex_d2.Thm_GlobalTheory_ProjSpace_aeval_ratio_surjective
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ProjFlat
open MvPolynomial TopologicalSpace GlobalTheory.ProjSpace GlobalTheory.ProjQuot GlobalTheory.QCoh.Qcqs
variable {R A : Type} [CommRing R] [CommRing A] {n : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type} (e : σ ≃ Fin (n + 1)) (I : Ideal (MvPolynomial σ R))
namespace GlobalTheory.ProjFlat
theorem _root_.solution (i : σ) :
    letI := (baseRingHom (emb e I ≫ PSpace.str R n) (emb e I ⁻¹ᵁ chart R n (e i))).hom.toAlgebra
    ∃ r : σ → Γ((formIdeal (numbered e I)).subscheme, emb e I ⁻¹ᵁ chart R n (e i)), r i = 1 ∧ Function.Surjective (aeval (R := R) r) ∧
      ∀ t (F : MvPolynomial σ R), F.IsHomogeneous t → (aeval r F = 0 ↔ ∃ k, X i ^ k * F ∈ I) := by
  letI := (baseRingHom (emb e I ≫ PSpace.str R n) (emb e I ⁻¹ᵁ chart R n (e i))).hom.toAlgebra
  have key : ∀ F : MvPolynomial σ R,
      aeval (fun j => pullRatio (emb e I) _ (e i) le_rfl (e j)) F =
        ((emb e I).app (chart R n (e i))).hom (aeval (ratio R n (e i)) (rename e F)) := fun F => by
    have h := congrArg (fun θ => θ (rename e F)) (appLE_comp_aeval_ratio (φ := emb e I) (i := e i) (hi := le_rfl))
    rw [Scheme.Hom.app_eq_appLE]
    refine Eq.trans ?_ h.symm
    rw [coe_eval₂Hom, eval₂_rename]
    rfl
  refine ⟨fun j => pullRatio (emb e I) _ (e i) le_rfl (e j), pullRatio_self, fun a => ?_, fun t F hF => ?_⟩
  · obtain ⟨b, rfl⟩ := (emb e I).app_surjective _ (isAffineOpen_chart R n (e i)) a
    obtain ⟨p, rfl⟩ := aeval_ratio_surjective R n (e i) b
    obtain ⟨q, rfl⟩ := rename_surjective (R := R) e e.surjective p
    exact ⟨q, key q⟩
  · rw [key, ← RingHom.mem_ker]
    have h := aeval_mem_formIdeal_iff (numbered e I) (e i) (hF.rename_isHomogeneous (f := e))
    rw [← (formIdeal (numbered e I)).ker_subschemeι_app] at h
    refine h.trans (exists_congr fun k => ?_)
    simp [numbered, rename_rename]
end GlobalTheory.ProjFlat
