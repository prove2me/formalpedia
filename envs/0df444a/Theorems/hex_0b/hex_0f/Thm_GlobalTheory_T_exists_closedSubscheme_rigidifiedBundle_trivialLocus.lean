-- Prove2me | Theorems.hex_0b.hex_0f.Thm_GlobalTheory_T_exists_closedSubscheme_rigidifiedBundle_trivialLocus
-- name    : GlobalTheory.T.exists_closedSubscheme_rigidifiedBundle_trivialLocus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:40.956588+00:00
-- url     : https://prove2.me/theorems/0b0ff6af-1273-55a5-b0c4-6fb09d338aca
-- title:
--   T: exists closed Subscheme rigidified Bundle trivial Locus
-- statement:
--   The T construction uses the exists closed Subscheme rigidified Bundle trivial Locus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedSubschemeRigidifiedBundleTrivialLocuStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedSubschemeRigidifiedBundleTrivialLocuStatement.lean#L9-L10

import Mathlib
import Definitions.hex_49.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemeRigidifiedBundleTrivialLocu
import Definitions.hex_e6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenPullComp
import Definitions.hex_6d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemeRigidifiedBundleTrivialLocuStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.TrivLocus
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_closedSubscheme_rigidifiedBundle_trivialLocus : ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (A : Over S) [GrpObj A] (L₀ N : LB A.left), IsAbelianScheme A → L₀.IsLB → Out.RelAmple A L₀ → N.IsLB → Out.Rigidified A N → ∀ x : S, ∃ (U : S.Opens) (Z : Scheme.{0}) (i : Z ⟶ U), x ∈ U ∧ IsClosedImmersion i ∧ ∀ (T : Scheme.{0}) (t : T ⟶ U), TrivCond A N T (t ≫ U.ι) ↔ ∃ z : T ⟶ Z, z ≫ i = t := by sorry
