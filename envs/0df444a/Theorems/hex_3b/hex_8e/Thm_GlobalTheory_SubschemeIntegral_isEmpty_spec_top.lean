-- Prove2me | Theorems.hex_3b.hex_8e.Thm_GlobalTheory_SubschemeIntegral_isEmpty_spec_top
-- name    : GlobalTheory.SubschemeIntegral.isEmpty_spec_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:05:42.528832+00:00
-- url     : https://prove2.me/theorems/3b8e88ea-721a-5c66-8f1b-15e6737f111a
-- title:
--   Subscheme Integral: is Empty spec top
-- statement:
--   The Subscheme Integral construction uses the is Empty spec top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOrIsEmptySubschemeOfPrimeCharts.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOrIsEmptySubschemeOfPrimeCharts.lean#L42-L47

import Mathlib
import Definitions.hex_a7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOrIsEmptySubschemeOfPrimeCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
open GlobalTheory GlobalTheory.SubschemeIntegral

theorem GlobalTheory.SubschemeIntegral.isEmpty_spec_top {Y : Scheme.{0}} (I : Y.IdealSheafData) (U : Y.affineOpens)
    (h : I.ideal U = ⊤) : IsEmpty (Spec (I.subschemeCover.X U)) := by sorry
