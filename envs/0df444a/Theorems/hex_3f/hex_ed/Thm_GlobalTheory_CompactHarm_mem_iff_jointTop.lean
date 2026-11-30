-- Prove2me | Theorems.hex_3f.hex_ed.Thm_GlobalTheory_CompactHarm_mem_iff_jointTop
-- name    : GlobalTheory.CompactHarm.mem_iff_jointTop
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:49:31.316881+00:00
-- url     : https://prove2.me/theorems/3fed9c31-c546-5d6f-b11c-87a40a6ab608
-- title:
--   Compact Harm: mem iff joint Top
-- statement:
--   The Compact Harm construction uses the mem iff joint Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L115-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L115-L151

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

theorem GlobalTheory.CompactHarm.mem_iff_jointTop (μ : Ix m 0 → ℚ) (μ' : Ix k l → ℚ) (P : Pol m 0 k l) :
    P ∈ hwSub (fockAct1 m 0 k l) μ ⊓ hwSub (fockAct2 m 0 k l) μ' ⊓
      Submodule.span ℂ (harm1 m 0 k l) ↔
    JointTop (zVar m k l) (yVar' m k l) (fun i => (shiftNu (cPair k l) μ (.inl i) : ℚ))
      (fun c => (shiftNu (cPair m 0) μ' (.inl c) : ℚ))
      (fun d => (-shiftNu (cPair m 0) μ' (.inr d.rev) : ℚ)) P := by sorry
