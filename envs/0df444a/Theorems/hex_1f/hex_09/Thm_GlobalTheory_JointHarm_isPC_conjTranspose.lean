-- Prove2me | Theorems.hex_1f.hex_09.Thm_GlobalTheory_JointHarm_isPC_conjTranspose
-- name    : GlobalTheory.JointHarm.isPC_conjTranspose
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:25:37.087991+00:00
-- url     : https://prove2.me/theorems/1f09ff6e-955c-4855-924d-45966face3c3
-- title:
--   Joint Harm: is PC conj Transpose
-- statement:
--   The Joint Harm construction uses the is PC conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L274-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L274-L277

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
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
variable {p q r s : ℕ}

theorem GlobalTheory.JointHarm.isPC_conjTranspose {Z : Mat p q} (h : IsPC Z) : IsPC Z.conjTranspose := by sorry
