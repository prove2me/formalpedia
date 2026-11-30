-- Prove2me | Theorems.hex_05.hex_14.Thm_GlobalTheory_CompactHarm_fock_action_right_block
-- name    : GlobalTheory.CompactHarm.fock_action_right_block
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:49:31.307971+00:00
-- url     : https://prove2.me/theorems/05146630-3e6e-5b59-ae5b-e1ea018e3923
-- title:
--   Compact Harm: fock action right block
-- statement:
--   The Compact Harm construction uses the fock action right block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L60-L70

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLineMatrixKroneckerRightFactor
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm
open GlobalTheory GlobalTheory.CompactHarm
variable {m k l : ℕ}

theorem GlobalTheory.CompactHarm.fock_action_right_block (d d' : Fin l) (P : Pol m 0 k l) :
    fockAct2 m 0 k l (Eab (.inr d.rev) (.inr d'.rev)) P = -rowOp ℂ (yVar' m k l) d' d P -
      (if d = d' then ((cPair m 0 : ℚ) : ℂ) else 0) • P := by sorry
