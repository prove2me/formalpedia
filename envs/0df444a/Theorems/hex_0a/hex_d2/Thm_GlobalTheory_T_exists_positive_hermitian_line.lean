-- Prove2me | Theorems.hex_0a.hex_d2.Thm_GlobalTheory_T_exists_positive_hermitian_line
-- name    : GlobalTheory.T.exists_positive_hermitian_line
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:14:18.374896+00:00
-- url     : https://prove2.me/theorems/0ad2b45c-3ebd-5c00-a81a-c7e265076216
-- title:
--   T: exists positive hermitian line
-- statement:
--   The T construction uses the exists positive hermitian line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsPositiveHermitianLineStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsPositiveHermitianLineStatement.lean#L12-L13

import Mathlib
import Definitions.hex_ee.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPositiveHermitianLine
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_e2.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPositiveHermitianLineStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_positive_hermitian_line : ∀ (II : IntersectionSystem) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (P : Ideal (MRing J)), IsFullIntersectionSystem II → ∃ A : HermLine J, (∀ k, A.a k = 1) ∧ IsPositiveRel P A ∧ IsConjInvariantH A ∧ ∀ W : Ideal (MRing J), IsArithVar W 1 → 0 ≤ II K J W 1 ![A] := by sorry
