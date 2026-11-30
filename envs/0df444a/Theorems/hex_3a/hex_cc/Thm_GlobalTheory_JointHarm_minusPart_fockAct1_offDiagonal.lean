-- Prove2me | Theorems.hex_3a.hex_cc.Thm_GlobalTheory_JointHarm_minusPart_fockAct1_offDiagonal
-- name    : GlobalTheory.JointHarm.minusPart_fockAct1_offDiagonal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:13:34.290811+00:00
-- url     : https://prove2.me/theorems/3acc0803-3726-5064-8060-bd654019effd
-- title:
--   Joint Harm: minus Part fock Act1 off Diagonal
-- statement:
--   The Joint Harm construction uses the minus Part fock Act1 off Diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L291-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L291-L303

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

theorem GlobalTheory.JointHarm.minusPart_fockAct1_offDiagonal {Z : Mat p q} (h : IsPC Z) (P : Pol p q r s) :
    minusPart (fockAct1 p q r s Z) P = ∑ c, ∑ a, ∑ b,
      if linePos ((c, a) : Ln r s p q) then 0 else -Z a b • pderiv (a, c) (pderiv (b, c) P) := by sorry
