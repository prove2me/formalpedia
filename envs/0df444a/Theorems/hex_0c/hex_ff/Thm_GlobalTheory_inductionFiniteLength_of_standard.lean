-- Prove2me | Theorems.hex_0c.hex_ff.Thm_GlobalTheory_inductionFiniteLength_of_standard
-- name    : GlobalTheory.inductionFiniteLength_of_standard
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T22:55:17.481345+00:00
-- url     : https://prove2.me/theorems/0cfff604-e727-4b1b-8fdd-eb9b945516ea
-- title:
--   Global Theory: induction Finite Length of standard
-- statement:
--   The Global Theory construction uses the induction Finite Length of standard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviBlocksParabolicInductionFiniteLength.lean#L253-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviBlocksParabolicInductionFiniteLength.lean#L253-L258

import Mathlib
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_1c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlocksParabolicInductionFiniteLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open GlobalTheory
open BlockReorder

theorem GlobalTheory.inductionFiniteLength_of_standard : GlobalTheory.Published.StandardFunctorsFiniteLength →
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
      GlobalTheory.SmGL.InductionFiniteLength k := by sorry
