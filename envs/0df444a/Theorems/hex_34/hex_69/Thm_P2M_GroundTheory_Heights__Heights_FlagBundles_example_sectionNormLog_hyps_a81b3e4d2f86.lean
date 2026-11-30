-- Prove2me | Theorems.hex_34.hex_69.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_example_sectionNormLog_hyps_a81b3e4d2f86
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_example_sectionNormLog_hyps_a81b3e4d2f86
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:25.67761+00:00
-- url     : https://prove2.me/theorems/34697a87-77ad-4873-8ac3-25c60d445e0b
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles example section Norm Log hyps a81b3e4d2f86: P2 M Ground Theory Heights  Heights Flag Bundles example section Norm Log hyps a81b3e4d2f86
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles example section Norm Log hyps a81b3e4d2f86 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles example section Norm Log hyps a81b3e4d2f86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/Statements.lean#L314-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/Statements.lean#L314-L321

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_example_sectionNormLog_hyps_a81b3e4d2f86 :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 ∧ ‖EuclideanSpace.single (1 : Fin 2) (1 : ℂ)‖ = 1 ∧
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∉ ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«example_sectionNormLog_hyps» := P2M_GroundTheory_Heights__Heights_FlagBundles_example_sectionNormLog_hyps_a81b3e4d2f86
