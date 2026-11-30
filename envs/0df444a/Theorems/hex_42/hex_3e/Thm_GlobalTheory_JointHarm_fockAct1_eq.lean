-- Prove2me | Theorems.hex_42.hex_3e.Thm_GlobalTheory_JointHarm_fockAct1_eq
-- name    : GlobalTheory.JointHarm.fockAct1_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:51:17.953319+00:00
-- url     : https://prove2.me/theorems/423e2bef-8573-4d09-9393-0b9aa5b431c6
-- title:
--   Joint Harm: fock Act1 eq
-- statement:
--   The Joint Harm construction uses the fock Act1 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L250-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L250-L250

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

theorem GlobalTheory.JointHarm.fockAct1_eq (Z : Mat p q) : fockAct1 p q r s Z = omAct p q r s (kron1 r s Z) := by sorry
