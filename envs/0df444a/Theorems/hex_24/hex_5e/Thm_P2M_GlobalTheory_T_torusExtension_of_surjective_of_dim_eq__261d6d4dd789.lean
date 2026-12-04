-- Prove2me | Theorems.hex_24.hex_5e.Thm_P2M_GlobalTheory_T_torusExtension_of_surjective_of_dim_eq__261d6d4dd789
-- name    : P2M_GlobalTheory_T_torusExtension_of_surjective_of_dim_eq__261d6d4dd789
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:52.673553+00:00
-- url     : https://prove2.me/theorems/245e235a-99a4-57bf-a1e3-3d96aba65e65
-- title:
--   P2 M Global Theory T torus Extension of surjective of dim eq  261d6d4dd789: P2 M Global Theory T torus Extension of surjective of dim eq  261d6d4dd789
-- statement:
--   The P2 M Global Theory T torus Extension of surjective of dim eq  261d6d4dd789 construction uses the P2 M Global Theory T torus Extension of surjective of dim eq  261d6d4dd789 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusExtensionOfSurjectiveOfDimEqStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusExtensionOfSurjectiveOfDimEqStatement.lean#L13-L14

import Mathlib
import Definitions.hex_d9.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionOfSurjectiveOfDimEq
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_c7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionOfSurjectiveOfDimEqStatement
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

theorem P2M_GlobalTheory_T_torusExtension_of_surjective_of_dim_eq__261d6d4dd789 : ∀ (k : Type) [Field k] [IsAlgClosed k] (G G' : Over (Sp k)) [GrpObj G] [GrpObj G'] (g : ℕ), SmConn G → SmConn G' → SmoothOfRelativeDimension g G.hom → SmoothOfRelativeDimension g G'.hom → Nonempty (TorusExtension G') → ∀ i : G ⟶ G', IsMonHom i → (∀ y : (𝟙_ (Over (Sp k)) ⟶ G'), ∃ x : (𝟙_ (Over (Sp k)) ⟶ G), x ≫ i = y) → Nonempty (TorusExtension G) := by sorry

alias «GlobalTheory».«T».«torusExtension_of_surjective_of_dim_eq'» := P2M_GlobalTheory_T_torusExtension_of_surjective_of_dim_eq__261d6d4dd789
