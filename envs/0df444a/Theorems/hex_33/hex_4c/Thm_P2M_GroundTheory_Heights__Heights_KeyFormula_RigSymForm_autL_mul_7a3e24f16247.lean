-- Prove2me | Theorems.hex_33.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_mul_7a3e24f16247
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_mul_7a3e24f16247
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:58:57.979145+00:00
-- url     : https://prove2.me/theorems/334cb27e-5ab2-5eb0-8147-e9a4ff5748b0
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form aut L mul 7a3e24f16247: P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form aut L mul 7a3e24f16247
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form aut L mul 7a3e24f16247 construction uses the P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form aut L mul 7a3e24f16247 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/TorsionAverageBasics.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/TorsionAverageBasics.lean#L29-L34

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_mul_7a3e24f16247 (d k : ℕ) (u v : Fin P.g → ℤ) (w : Fin P.g → ℂ) :
    P.autL (d * k) u v w = P.autL d u v w ^ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«RigSymForm».«autL_mul» := P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_mul_7a3e24f16247
