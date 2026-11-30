-- Prove2me | solution 1 for GlobalTheory.Ex.IntVal.exists_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:45:58.604127+00:00
-- url     : https://prove2.me/submissions/8563364e-2cde-42f9-9dc2-8f839fd3de51

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBimultiplicativeOfSecondQuotConst
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBase
import Theorems.hex_14.hex_82.Thm_GlobalTheory_Ex_IntVal_ext_unique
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.IntVal
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} {ν : NumOf D F N} {S : ValuationSubring F}
namespace GlobalTheory.Ex.IntVal
theorem _root_.solution (hI : ν.Integral S) (g : R →+* S) (hg : spMap S.subtype ≫ spMap g = (TF (R := R) F).hom)
    (x : TF (R := R) F ⟶ D.P.A) :
    ∃ x₀ : Over.mk (spMap g) ⟶ D.P.A, (Over.homMk (spMap S.subtype) hg : TF (R := R) F ⟶ Over.mk (spMap g)) ≫ x₀ = x := by
  obtain ⟨x₁, e, -⟩ := hI x
  refine ⟨Over.homMk x₁ (ext_unique S ?_), Over.OverMorphism.ext e⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.P.A.hom) e).trans ((Over.w x).trans hg.symm))
end GlobalTheory.Ex.IntVal
