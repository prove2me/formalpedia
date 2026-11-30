-- Prove2me | Theorems.hex_28.hex_a0.Thm_GroundTheory_Automorphic_Parabolic_sum_blockSize
-- name    : GroundTheory.Automorphic.Parabolic.sum_blockSize
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:27:05.531726+00:00
-- url     : https://prove2.me/theorems/28a02472-7191-5d3a-81d1-3b5d9b2fd6b8
-- title:
--   Parabolic: sum block Size
-- statement:
--   The Parabolic construction uses the sum block Size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesProduct.lean#L210-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesProduct.lean#L210-L213

import Mathlib
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {n : ℕ} {α : Type*} [LinearOrder α] (β : Fin n → α)

theorem GroundTheory.Automorphic.Parabolic.sum_blockSize : ∑ a : Set.range β, blockSize β a = n := by sorry
