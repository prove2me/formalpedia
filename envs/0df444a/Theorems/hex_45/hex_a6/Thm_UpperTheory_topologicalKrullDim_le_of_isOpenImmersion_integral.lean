-- Prove2me | Theorems.hex_45.hex_a6.Thm_UpperTheory_topologicalKrullDim_le_of_isOpenImmersion_integral
-- name    : UpperTheory.topologicalKrullDim_le_of_isOpenImmersion_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:25:38.566612+00:00
-- url     : https://prove2.me/theorems/45a65400-e1b0-5051-9d84-4b7f6d718772
-- title:
--   Upper Theory: topological Krull Dim le of is Open Immersion integral
-- statement:
--   The Upper Theory construction uses the topological Krull Dim le of is Open Immersion integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TopologicalKrullDimLeOfIsOpenImmersionIntegral.lean#L41-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TopologicalKrullDimLeOfIsOpenImmersionIntegral.lean#L41-L63

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_4d.hex_37.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TopologicalKrullDimLeOfIsOpenImmersionIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4

theorem UpperTheory.topologicalKrullDim_le_of_isOpenImmersion_integral :
    ∀ (k : Type) [Field k] {Y D : Scheme.{0}} [IsIntegral Y] (t : Y ⟶ Sp k) [LocallyOfFiniteType t] (j : D ⟶ Y) [IsOpenImmersion j] [Nonempty D], topologicalKrullDim Y ≤ topologicalKrullDim D := by sorry
