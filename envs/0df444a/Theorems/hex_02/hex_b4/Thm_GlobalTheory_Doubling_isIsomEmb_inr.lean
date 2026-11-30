-- Prove2me | Theorems.hex_02.hex_b4.Thm_GlobalTheory_Doubling_isIsomEmb_inr
-- name    : GlobalTheory.Doubling.isIsomEmb_inr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:52:33.923125+00:00
-- url     : https://prove2.me/theorems/02b4d9d3-ba32-54d6-b9cb-d7e2866fae3c
-- title:
--   Doubling: is Isom Emb inr
-- statement:
--   The Doubling construction uses the is Isom Emb inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsGLSubmatrix.lean#L117-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsGLSubmatrix.lean#L117-L121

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

theorem GlobalTheory.Doubling.isIsomEmb_inr (V W : HSpace E) : HSpace.IsIsomEmb W (hsum V W) (LinearMap.inr E V.V W.V) := by sorry
