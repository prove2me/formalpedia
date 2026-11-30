-- Prove2me | Theorems.hex_07.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_eval_pullback_94d345000549
-- name    : P2M_GroundTheory_Heights__Heights_ComplexSets_eval_pullback_94d345000549
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T00:58:27.538539+00:00
-- url     : https://prove2.me/theorems/07ee541f-83d3-49c4-9e63-ba3376142c7c
-- title:
--   P2 M Ground Theory Heights  Heights Complex Sets eval pullback 94d345000549: P2 M Ground Theory Heights  Heights Complex Sets eval pullback 94d345000549
-- statement:
--   The P2 M Ground Theory Heights  Heights Complex Sets eval pullback 94d345000549 construction uses the P2 M Ground Theory Heights  Heights Complex Sets eval pullback 94d345000549 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PBadSetSmaller.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PBadSetSmaller.lean#L11-L21

import Mathlib
import Definitions.hex_6e.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Statements
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ComplexSets
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ComplexSets_eval_pullback_94d345000549 {n d : ℕ} (A : Matrix (Fin d) (Fin n) ℂ) (P : MvPolynomial (Fin d) ℂ)
    (x : Fin n → ℂ) : eval x (pullback A P) = eval (A.mulVec x) P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ComplexSets».«eval_pullback» := P2M_GroundTheory_Heights__Heights_ComplexSets_eval_pullback_94d345000549
