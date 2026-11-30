-- Prove2me | Theorems.hex_06.hex_7b.Thm_GlobalTheory_CompactHarm_mem_span_harm1_iff
-- name    : GlobalTheory.CompactHarm.mem_span_harm1_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:49:20.054022+00:00
-- url     : https://prove2.me/theorems/067beb3f-6169-50ed-84ed-6ff4fcb7e3b1
-- title:
--   Compact Harm: mem span harm1 iff
-- statement:
--   The Compact Harm construction uses the mem span harm1 iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L100-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L100-L113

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

theorem GlobalTheory.CompactHarm.mem_span_harm1_iff (P : Pol m 0 k l) :
    P ∈ Submodule.span ℂ (harm1 m 0 k l) ↔ P ∈ harm1 m 0 k l := by sorry
