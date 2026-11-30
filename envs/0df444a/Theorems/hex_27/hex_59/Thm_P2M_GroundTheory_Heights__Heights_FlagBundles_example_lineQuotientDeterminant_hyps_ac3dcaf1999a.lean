-- Prove2me | Theorems.hex_27.hex_59.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_example_lineQuotientDeterminant_hyps_ac3dcaf1999a
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_example_lineQuotientDeterminant_hyps_ac3dcaf1999a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:18.160432+00:00
-- url     : https://prove2.me/theorems/27598b49-8e8f-4071-8874-029d2b477dca
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles example line Quotient Determinant hyps ac3dcaf1999a: P2 M Ground Theory Heights  Heights Flag Bundles example line Quotient Determinant hyps ac3dcaf199
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles example line Quotient Determinant hyps ac3dcaf1999a construction uses the P2 M Ground Theory Heights  Heights Flag Bundles example line Quotient Determinant hyps ac3dcaf1999a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/Statements.lean#L302-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/Statements.lean#L302-L310

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_example_lineQuotientDeterminant_hyps_ac3dcaf1999a :
    Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 ∧
    Module.finrank ℂ (ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = 1 ∧
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∧
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«example_lineQuotientDeterminant_hyps» := P2M_GroundTheory_Heights__Heights_FlagBundles_example_lineQuotientDeterminant_hyps_ac3dcaf1999a
