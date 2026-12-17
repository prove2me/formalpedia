-- Prove2me | Theorems.hex_0d.hex_e3.Thm_GlobalTheory_T_card_torsion_geometricPoints_eq_pow_two_dim
-- name    : GlobalTheory.T.card_torsion_geometricPoints_eq_pow_two_dim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:23:28.079873+00:00
-- url     : https://prove2.me/theorems/0de374ad-07a8-52dc-a734-2133ab6518f2
-- title:
--   T: card torsion geometric Points eq pow two dim
-- statement:
--   The T construction uses the card torsion geometric Points eq pow two dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardTorsionGeometricPointsEqPowTwoDimStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardTorsionGeometricPointsEqPowTwoDimStatement.lean#L10-L11

import Mathlib
import Definitions.hex_97.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionGeometricPointsEqPowTwoDim
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_95.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionGeometricPointsEqPowTwoDimStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_torsion_geometricPoints_eq_pow_two_dim : ∀ (K : Type) [Field K] (A : AbVar K) (n : ℕ), (n : K) ≠ 0 → Nat.card {x : A.Pt // x ^ n = 1} = n ^ (2 * A.dim) := by sorry
