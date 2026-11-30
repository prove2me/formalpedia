-- Prove2me | Theorems.hex_3e.hex_f7.Thm_GlobalTheory_Doubling_exists_GL_submatrix
-- name    : GlobalTheory.Doubling.exists_GL_submatrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:52:34.003303+00:00
-- url     : https://prove2.me/theorems/3ef7cb00-9220-54f6-abb3-e2acd1bbef53
-- title:
--   Doubling: exists GL submatrix
-- statement:
--   The Doubling construction uses the exists GL submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsGLSubmatrix.lean#L123-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsGLSubmatrix.lean#L123-L127

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_f0.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemSiegelOfIffRightAct
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open NumberField Matrix Formalism.BasicNotions Formalism.UG GlobalTheory.AdelicU
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.Doubling.exists_GL_submatrix {A m n : Type} [CommRing A] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P : GL m A) (e : n ≃ m) : ∃ P' : GL n A, P'.1 = P.1.submatrix e e := by sorry
