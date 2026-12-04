-- Prove2me | solution 1 for GlobalTheory.DvrDeg.exists_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:33:43.149789+00:00
-- url     : https://prove2.me/submissions/8edbf0a0-900d-4a01-8f25-32df9ae9526f

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsDegenerationDataExtensionOverDvr
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DvrDeg
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull GlobalTheory.PsiEvenPull
attribute [local instance] Over.cartesianMonoidalCategory
variable (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
variable {V K}
namespace GlobalTheory.DvrDeg
theorem _root_.solution {A : Over (Sp V)} {A' : Over (Sp K)} [GrpObj A] [GrpObj A'] [IsProper A.hom]
    {Φ : A'.left ⟶ A.left} (gp : IsGrpPullback A' A (spMap (algebraMap V K)) Φ) {X : Type} [Add X]
    (c : X → (𝟙_ (Over (Sp K)) ⟶ A')) (hc : ∀ a b, c (a + b) = c a * c b) :
    ∃ c₀ : X → (𝟙_ (Over (Sp V)) ⟶ A), (∀ a b, c₀ (a + b) = c₀ a * c₀ b) ∧
      ∀ x, (c x).left ≫ Φ = spMap (algebraMap V K) ≫ (c₀ x).left := by
  have hE : ValuativeCriterion.Existence A.hom := by
    have h : UniversallyClosed A.hom := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  have ex : ∀ x, ∃ c₀ : 𝟙_ (Over (Sp V)) ⟶ A, (c x).left ≫ Φ = spMap (algebraMap V K) ≫ c₀.left := fun x => by
    let Q : ValuativeCommSq A.hom :=
      { R := V, K := K, i₁ := (c x).left ≫ Φ, i₂ := 𝟙 _, commSq := ⟨by
          rw [Category.assoc, gp.1.w, ← Category.assoc, Over.w]
          exact (Category.id_comp _).trans (Category.comp_id _).symm⟩ }
    obtain ⟨⟨l, h1, h2⟩⟩ := hE Q
    exact ⟨Over.homMk l h2, h1.symm⟩
  choose c₀ h₀ using ex
  refine ⟨c₀, fun a b => ?_, h₀⟩
  have e : spMap (algebraMap V K) ≫ (c₀ (a + b)).left = spMap (algebraMap V K) ≫ (c₀ a * c₀ b).left := by
    rw [← h₀, hc]
    exact mul_push gp (T' := 𝟙_ _) (T := 𝟙_ _) _ (h₀ a) (h₀ b)
  let Q : ValuativeCommSq A.hom :=
    { R := V, K := K, i₁ := spMap (algebraMap V K) ≫ (c₀ (a + b)).left, i₂ := 𝟙 _,
      commSq := ⟨(Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w (c₀ (a + b))))⟩ }
  have := (IsSeparated.valuativeCriterion A.hom Q).elim ⟨(c₀ (a + b)).left, rfl, Over.w _⟩
    ⟨(c₀ a * c₀ b).left, e.symm, Over.w _⟩
  exact Over.OverMorphism.ext (congrArg CommSq.LiftStruct.l this)
end GlobalTheory.DvrDeg
