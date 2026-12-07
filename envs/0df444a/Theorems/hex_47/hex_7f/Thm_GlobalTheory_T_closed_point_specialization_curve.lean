-- Prove2me | Theorems.hex_47.hex_7f.Thm_GlobalTheory_T_closed_point_specialization_curve
-- name    : GlobalTheory.T.closed_point_specialization_curve
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:04:07.416918+00:00
-- url     : https://prove2.me/theorems/477f8871-99c8-5d0d-a227-ceebdfce2f94
-- title:
--   T: closed point specialization curve
-- statement:
--   The T construction uses the closed point specialization curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedPointSpecializationCurveStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedPointSpecializationCurveStatement.lean#L7-L10

import Mathlib
import Definitions.hex_09.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointSpecializationCurve
import Mathlib
import Definitions.hex_8f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointSpecializationCurveStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.closed_point_specialization_curve : ∀ (κ : Type) [Field κ] (V : Scheme.{0}) [IsIntegral V] (q : V ⟶ Spec (CommRingCat.of κ)) [LocallyOfFiniteType q]
    (x : V) (U : V.Opens), IsClosed ({x} : Set V) → (∃ v, v ∈ U) → x ∉ U →
    ∃ y : V, y ∈ U ∧ y ⤳ x ∧ topologicalKrullDim (closure ({y} : Set V)) = 1 := by sorry
