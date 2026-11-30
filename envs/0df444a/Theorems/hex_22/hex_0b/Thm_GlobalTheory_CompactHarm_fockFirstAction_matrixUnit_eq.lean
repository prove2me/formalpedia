-- Prove2me | Theorems.hex_22.hex_0b.Thm_GlobalTheory_CompactHarm_fockFirstAction_matrixUnit_eq
-- name    : GlobalTheory.CompactHarm.fockFirstAction_matrixUnit_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:50:47.762135+00:00
-- url     : https://prove2.me/theorems/220b1bac-defa-5dcd-8d0f-35b9a8523485
-- title:
--   Compact Harm: fock First Action matrix Unit eq
-- statement:
--   The Compact Harm construction uses the fock First Action matrix Unit eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L34-L46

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

theorem GlobalTheory.CompactHarm.fockFirstAction_matrixUnit_eq (i j : Fin m) (P : Pol m 0 k l) :
    fockAct1 m 0 k l (Eab (.inl i) (.inl j)) P = mixedOp ℂ (zVar m k l) (yVar' m k l) i j P +
      (if i = j then ((cPair k l : ℚ) : ℂ) else 0) • P := by sorry
