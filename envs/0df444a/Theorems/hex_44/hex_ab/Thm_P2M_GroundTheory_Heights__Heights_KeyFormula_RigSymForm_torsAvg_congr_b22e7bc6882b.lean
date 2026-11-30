-- Prove2me | Theorems.hex_44.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_congr_b22e7bc6882b
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_congr_b22e7bc6882b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:58:47.836628+00:00
-- url     : https://prove2.me/theorems/44abec10-b93d-4fe7-8a20-860efc185163
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form tors Avg congr b22e7bc6882b: P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form tors Avg congr b22e7bc6882b
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form tors Avg congr b22e7bc6882b construction uses the P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form tors Avg congr b22e7bc6882b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/TorsionAverageBasics.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/TorsionAverageBasics.lean#L36-L40

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_86.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverageBasics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.RigSymForm
variable {K : Type} [Field K] [Algebra K ℂ] (P : RigSymForm K)

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_congr_b22e7bc6882b {N m : ℕ} {F₁ F₂ : P.Fn} {z : Fin P.g → ℂ}
    (h : ∀ u v : Fin P.g → Fin m, F₁ (z + (m : ℂ)⁻¹ • P.latVec (torsIdx u) (torsIdx v)) =
      F₂ (z + (m : ℂ)⁻¹ • P.latVec (torsIdx u) (torsIdx v))) :
    P.torsAvg N m F₁ z = P.torsAvg N m F₂ z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«RigSymForm».«torsAvg_congr» := P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_congr_b22e7bc6882b
