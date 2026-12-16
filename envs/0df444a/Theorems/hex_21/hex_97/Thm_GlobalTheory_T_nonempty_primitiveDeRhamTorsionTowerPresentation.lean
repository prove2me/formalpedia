-- Prove2me | Theorems.hex_21.hex_97.Thm_GlobalTheory_T_nonempty_primitiveDeRhamTorsionTowerPresentation
-- name    : GlobalTheory.T.nonempty_primitiveDeRhamTorsionTowerPresentation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T15:07:01.096988+00:00
-- url     : https://prove2.me/theorems/21979b6c-3b55-572a-b11d-db6e5a3e2948
-- title:
--   T: nonempty primitive De Rham Torsion Tower Presentation
-- statement:
--   The T construction uses the nonempty primitive De Rham Torsion Tower Presentation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyPrimitiveDeRhamTorsionTowerPresentationStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyPrimitiveDeRhamTorsionTowerPresentationStatement.lean#L10-L11

import Mathlib
import Definitions.hex_67.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyPrimitiveDeRhamTorsionTowerPresentation
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_3d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyPrimitiveDeRhamTorsionTowerPresentationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonempty_primitiveDeRhamTorsionTowerPresentation : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (p : ℕ) (G : PDivGroup p R) (t : G.TorsionTower A) (c : primDR A), Nonempty (Dat t c) := by sorry
