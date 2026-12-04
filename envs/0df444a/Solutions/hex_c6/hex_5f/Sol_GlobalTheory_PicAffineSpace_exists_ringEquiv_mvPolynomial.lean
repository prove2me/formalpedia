-- Prove2me | solution 1 for GlobalTheory.PicAffineSpace.exists_ringEquiv_mvPolynomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:08:31.509154+00:00
-- url     : https://prove2.me/submissions/90b07e50-d02b-4be9-96d7-99785cae9104

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_f3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqueFactorizationMonoidAddMonoidAlgebraOfFree
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_25.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLbIsoPullAffineSpace
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PicAffineSpace
variable {X Y : Scheme.{0}}
namespace GlobalTheory.PicAffineSpace
theorem _root_.solution {K σ : Type} [CommRing K] {f : X ⟶ Spec (CommRingCat.of K)}
    {p : Y ⟶ X} {f' : Y ⟶ Spec (CommRingCat.of (MvPolynomial σ K))}
    (H : IsPullback p f' f (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial σ K)))))
    {V : X.Opens} (hV : IsAffineOpen V) :
    ∃ E : MvPolynomial σ Γ(X, V) ≃+* Γ(Y, p ⁻¹ᵁ V), ∀ a, E (MvPolynomial.C a) = (p.app V).hom a := by
  letI := cstAlgebra f V
  letI : Algebra (MvPolynomial σ K) (MvPolynomial σ Γ(X, V)) := MvPolynomial.algebraMvPolynomial
  have h₁ := isPushout_cst H hV (V' := p ⁻¹ᵁ V) rfl
  have h₂ := CommRingCat.isPushout_iff_isPushout.mpr
    (inferInstance : Algebra.IsPushout K (MvPolynomial σ K) Γ(X, V) (MvPolynomial σ Γ(X, V)))
  refine ⟨(IsPushout.isoIsPushout _ _ h₂ h₁).commRingCatIsoToRingEquiv, fun a => ?_⟩
  have := congrArg (fun q => q.hom a) (IsPushout.inr_isoIsPushout_hom _ _ h₂ h₁)
  rw [Scheme.Hom.app_eq_appLE]
  exact this
end GlobalTheory.PicAffineSpace
