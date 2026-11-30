-- Prove2me | solution 1 for GlobalTheory.T.isFinite_ker_of_surj_points_same_dimension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:22:30.263277+00:00
-- url     : https://prove2.me/submissions/4c7d9055-f158-476f-99e3-34e23d3d6bd4

import Mathlib
import Definitions.hex_91.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFiniteKerOfSurjPointsSameDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_40.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFiniteKerOfSurjPointsSameDimensionStatement
import Theorems.hex_3d.hex_75.Thm_GlobalTheory_SS_isFinite_ker_of_surjective_points_of_dim_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] (G G' : Over (Sp k)) [GrpObj G] [GrpObj G'] (g : ℕ), SmConn G → SmConn G' → SmoothOfRelativeDimension g G.hom → SmoothOfRelativeDimension g G'.hom → ∀ i : G ⟶ G', IsMonHom i → (∀ y : (𝟙_ (Over (Sp k)) ⟶ G'), ∃ x : (𝟙_ (Over (Sp k)) ⟶ G), x ≫ i = y) → IsFinite (pullback.snd i (η[G'] : 𝟙_ _ ⟶ G')).left := by
  first | exact @GlobalTheory.SS.isFinite_ker_of_surjective_points_of_dim_eq | exact GlobalTheory.SS.isFinite_ker_of_surjective_points_of_dim_eq | (intros; apply GlobalTheory.SS.isFinite_ker_of_surjective_points_of_dim_eq <;> assumption)
end _root_.GlobalTheory.T
