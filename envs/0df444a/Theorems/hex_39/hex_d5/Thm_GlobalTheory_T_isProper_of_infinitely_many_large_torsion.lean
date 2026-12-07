-- Prove2me | Theorems.hex_39.hex_d5.Thm_GlobalTheory_T_isProper_of_infinitely_many_large_torsion
-- name    : GlobalTheory.T.isProper_of_infinitely_many_large_torsion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:59:00.955069+00:00
-- url     : https://prove2.me/theorems/39d57a04-58b6-5d55-a54a-ba54318fb069
-- title:
--   T: is Proper of infinitely many large torsion
-- statement:
--   The T construction uses the is Proper of infinitely many large torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProperOfInfinitelyManyLargeTorsionCountsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProperOfInfinitelyManyLargeTorsionCountsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_aa.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperOfInfinitelyManyLargeTorsionCounts
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_4f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperOfInfinitelyManyLargeTorsionCountsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isProper_of_infinitely_many_large_torsion : ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Over (Sp k)) [GrpObj G], GlobalTheory.SS.SmConn G → ∀ g : ℕ, SmoothOfRelativeDimension g G.hom → ∀ C : ℕ, {m : ℕ | (m : k) ≠ 0 ∧ ∃ s : Finset (𝟙_ (Over (Sp k)) ⟶ G), (∀ x ∈ s, x ^ m = 1) ∧ m ^ (2 * g) ≤ C * s.card}.Infinite → IsProper G.hom := by sorry
