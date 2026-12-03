-- Prove2me | Theorems.hex_08.hex_9a.Thm_UpperTheory_projBundleData_existsUnique_simplex_of_vertices
-- name    : UpperTheory.projBundleData_existsUnique_simplex_of_vertices
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T01:14:23.449748+00:00
-- url     : https://prove2.me/theorems/089a566c-03ef-5836-87fe-8299b029b211
-- title:
--   Upper Theory: proj Bundle Data exists Unique simplex of vertices
-- statement:
--   The Upper Theory construction uses the proj Bundle Data exists Unique simplex of vertices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ProjBundleDataExistsUniqueSimplexOfVertices.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ProjBundleDataExistsUniqueSimplexOfVertices.lean#L8-L30

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Definitions.hex_3c.hex_d0.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataSimplexExtOfVertices
import Definitions.hex_4a.hex_c8.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataExistsSimplexOfRel
import Definitions.hex_80.hex_bc.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataExistsUniqueSimplexOfVertices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G

theorem UpperTheory.projBundleData_existsUnique_simplex_of_vertices :
    ∀ {T W : Scheme.{0}} {r : T ⟶ W} {d : ℕ} (P : PBData r d) (n : ℕ) (U : Scheme.{0}) (t : Fin (n + 1) → Sx P.S 0 U),
        (∀ i j, (P.pS.app (op ⦋0⦌)).app (op U) (t i) = (P.pS.app (op ⦋0⦌)).app (op U) (t j)) →
        ∃! z : Sx P.S n U, ∀ i, Sx.along z (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) = t i := by sorry
