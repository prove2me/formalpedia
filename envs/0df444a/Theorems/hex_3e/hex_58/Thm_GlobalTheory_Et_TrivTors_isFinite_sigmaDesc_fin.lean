-- Prove2me | Theorems.hex_3e.hex_58.Thm_GlobalTheory_Et_TrivTors_isFinite_sigmaDesc_fin
-- name    : GlobalTheory.Et.TrivTors.isFinite_sigmaDesc_fin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:44:16.396154+00:00
-- url     : https://prove2.me/theorems/3e58f07d-39f1-4b06-b5f1-1f3666336271
-- title:
--   Triv Tors: is Finite sigma Desc fin
-- statement:
--   The Triv Tors construction uses the is Finite sigma Desc fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEtaleSurjectiveProj.lean#L39-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEtaleSurjectiveProj.lean#L39-L49

import Mathlib
import Definitions.hex_58.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftZero
import Definitions.hex_45.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtaleSurjectiveProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.Et.TrivTors
noncomputable section
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.TrivTors

theorem GlobalTheory.Et.TrivTors.isFinite_sigmaDesc_fin (V : Scheme.{0}) : ∀ k : ℕ, IsFinite (Sigma.desc fun _ : Fin k => 𝟙 V)
  := by sorry
