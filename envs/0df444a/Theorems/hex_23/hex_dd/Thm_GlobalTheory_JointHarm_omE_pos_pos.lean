-- Prove2me | Theorems.hex_23.hex_dd.Thm_GlobalTheory_JointHarm_omE_pos_pos
-- name    : GlobalTheory.JointHarm.omE_pos_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:25:29.159141+00:00
-- url     : https://prove2.me/theorems/23dd8340-8973-4e56-8c99-34c94fd974c6
-- title:
--   Joint Harm: om E pos pos
-- statement:
--   The Joint Harm construction uses the om E pos pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L160-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L160-L163

import Mathlib
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {σ : Type} {p q r s : ℕ}
variable {e : Ln p q r s → σ} (he : Function.Injective e)
include he
omit he

theorem GlobalTheory.JointHarm.omE_pos_pos {l l' : Ln p q r s} (h : linePos l = true) (h' : linePos l' = true)
    (P : Pol p q r s) : omE l l' P = X l * pderiv l' P + (if l = l' then (1 / 2 : ℂ) else 0) • P := by sorry
