-- Prove2me | solution 1 for GlobalTheory.T.exists_periodSpace_perm_of_complexAut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:10:14.277278+00:00
-- url     : https://prove2.me/submissions/4ef20bbd-632e-45cd-9849-a4b647b23046

import Mathlib
import Definitions.hex_f8.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPeriodSpacePermOfComplexAut
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_03.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPeriodSpacePermOfComplexAutStatement
import Theorems.hex_2d.hex_51.Thm_GlobalTheory_ConjPermutesAnyLevel_exists_perm
import Theorems.hex_e3.hex_c6.Thm_GlobalTheory_ConjPermutes_exists_perm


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (σ : KA l →+* ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (F : FamilyUnif Xo σ ty), 1 ≤ D.p + D.q → σ (baseKA l).ρ = H.rt0 → IsTypeFn H D.p D.q ty → (∀ x : KA l, σ x = (x : ℂ)) → ∀ τ : ℂ ≃+* ℂ, (∀ x : KA l, τ (x : ℂ) = x) → ∃ π : Equiv.Perm (Fin F.n), ConjugationPermutesPeriods F τ π := by
  first | exact @GlobalTheory.ConjPermutesAnyLevel.exists_perm | exact GlobalTheory.ConjPermutesAnyLevel.exists_perm | (intros; apply GlobalTheory.ConjPermutesAnyLevel.exists_perm <;> assumption)
end _root_.GlobalTheory.T
