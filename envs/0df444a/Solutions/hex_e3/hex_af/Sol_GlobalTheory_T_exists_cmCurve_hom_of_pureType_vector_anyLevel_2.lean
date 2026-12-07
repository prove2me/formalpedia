-- Prove2me | solution 2 for GlobalTheory.T.exists_cmCurve_hom_of_pureType_vector_anyLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:33:18.045897+00:00
-- url     : https://prove2.me/submissions/4abe48b4-98d7-4dce-b4e0-cec5f2753c52

import Mathlib
import Definitions.hex_0d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCmCurveHomOfPureTypeVectorAnyLevel
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_59.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCmCurveHomOfPureTypeVectorAnyLevelStatement
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_CompRat_exists_hom_of_pureType_of_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (σ : KA l →+* ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (F : FamilyUnif Xo σ ty), 1 ≤ D.p + D.q → σ (baseKA l).ρ = H.rt0 → IsTypeFn H D.p D.q ty → ∀ C : Curve H, ∀ (i : Fin F.n) (P : (F.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (F.Di i) ty P), ∀ (ε : ℤˣ), ∀ a ∈ lat hP (((ε : ℤ) : ℂ) * H.rt0), ∃ φ : C.P.A.left ⟶ Xo.univ.t.G.left, φ ≫ Xo.univ.t.G.hom = C.P.A.hom ≫ F.u i P ∧ ∀ z : ℂ, C.pt z ≫ φ = (F.ex i P (z • P a)).left := by
  first | exact @GlobalTheory.CompRat.exists_hom_of_pureType_of_level | exact GlobalTheory.CompRat.exists_hom_of_pureType_of_level | (intros; apply GlobalTheory.CompRat.exists_hom_of_pureType_of_level <;> assumption)
end _root_.GlobalTheory.T
