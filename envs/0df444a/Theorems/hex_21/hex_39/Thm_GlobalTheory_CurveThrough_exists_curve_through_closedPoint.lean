-- Prove2me | Theorems.hex_21.hex_39.Thm_GlobalTheory_CurveThrough_exists_curve_through_closedPoint
-- name    : GlobalTheory.CurveThrough.exists_curve_through_closedPoint
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T18:53:36.776742+00:00
-- url     : https://prove2.me/theorems/21395232-9260-5061-b21a-1a285862920a
-- title:
--   Curve Through: exists curve through closed Point
-- statement:
--   The Curve Through construction uses the exists curve through closed Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedPointSpecializationCurve.lean#L11-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedPointSpecializationCurve.lean#L11-L117

import Mathlib
import Definitions.hex_20.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqOfIsIsoRestrict
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_f5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringLiftOfSpecialFibre
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_09.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointSpecializationCurve
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Topology
open GlobalTheory GlobalTheory.CurveThrough

theorem GlobalTheory.CurveThrough.exists_curve_through_closedPoint :
    ∀ (κ : Type) [Field κ] (V : Scheme.{0}) [IsIntegral V] (q : V ⟶ Spec (CommRingCat.of κ))
    [LocallyOfFiniteType q] (x : V) (U : V.Opens), IsClosed ({x} : Set V) → (∃ v, v ∈ U) →
    x ∉ U → ∃ y : V, y ∈ U ∧ y ⤳ x ∧ topologicalKrullDim (closure ({y} : Set V)) = 1 := by sorry
