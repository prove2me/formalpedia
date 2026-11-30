-- Prove2me | Theorems.hex_1c.hex_66.Thm_GlobalTheory_FockSwap_rename_omE
-- name    : GlobalTheory.FockSwap.rename_omE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:29:21.799306+00:00
-- url     : https://prove2.me/theorems/1c66dc1b-2781-5b2d-8c15-9577ad79337b
-- title:
--   Fock Swap: rename om E
-- statement:
--   The Fock Swap construction uses the rename om E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockDualPairSwapSymmetry.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockDualPairSwapSymmetry.lean#L32-L39

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDualPairSwapSymmetry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockSwap
variable {p q r s : ℕ}

theorem GlobalTheory.FockSwap.rename_omE (l l' : Ln p q r s) (P : Pol p q r s) :
    rename Prod.swap (omE l l' P) =
      omE (l.swap : Ln r s p q) l'.swap (rename Prod.swap P) := by sorry
