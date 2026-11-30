-- Prove2me | Theorems.hex_1a.hex_70.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_add_f6287cc15da4
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_add_f6287cc15da4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:59:00.793759+00:00
-- url     : https://prove2.me/theorems/1a70c7d6-fefc-56ae-8955-f6d015f47814
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form aut L add f6287cc15da4: P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form aut L add f6287cc15da4
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form aut L add f6287cc15da4 construction uses the P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form aut L add f6287cc15da4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/TorsionAverageBasics.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/TorsionAverageBasics.lean#L25-L27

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_add_f6287cc15da4 (N₁ N₂ : ℕ) (u v : Fin P.g → ℤ) (w : Fin P.g → ℂ) :
    P.autL (N₁ + N₂) u v w = P.autL N₁ u v w * P.autL N₂ u v w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«RigSymForm».«autL_add» := P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_add_f6287cc15da4
