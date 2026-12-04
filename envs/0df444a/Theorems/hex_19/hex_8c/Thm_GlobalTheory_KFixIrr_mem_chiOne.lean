-- Prove2me | Theorems.hex_19.hex_8c.Thm_GlobalTheory_KFixIrr_mem_chiOne
-- name    : GlobalTheory.KFixIrr.mem_chiOne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:28:21.946022+00:00
-- url     : https://prove2.me/theorems/198c8237-b78b-583d-9646-9171edec46f0
-- title:
--   KFix Irr: mem chi One
-- statement:
--   The KFix Irr construction uses the mem chi One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TprodMemTensSpan.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TprodMemTensSpan.lean#L14-L17

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift
open GlobalTheory GlobalTheory.KFixIrr

theorem GlobalTheory.KFixIrr.mem_chiOne {P Q R S : ℕ} (x : ℚ) (f : Formalism.BasicNotions.TH.Pol P Q R S) :
    f ∈ chiOne P Q R S x ↔ ∀ X : Mat P Q, IsKC X → fockAct1 P Q R S X f = ((x : ℂ) * X.trace) • f := by sorry
