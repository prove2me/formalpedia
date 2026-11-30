-- Prove2me | Theorems.hex_1a.hex_fb.Thm_GlobalTheory_LowestTypeDrop_bound_pos
-- name    : GlobalTheory.LowestTypeDrop.bound_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:40:21.245037+00:00
-- url     : https://prove2.me/theorems/1afb94af-5dcf-5de8-bcc4-094a9d8ee6f0
-- title:
--   Lowest Type Drop: bound pos
-- statement:
--   The Lowest Type Drop construction uses the bound pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L72-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L72-L102

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestTypeNotJointShapeSmallerPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypeDrop

theorem GlobalTheory.LowestTypeDrop.bound_pos (A B C D : List ℚ) (m : ℚ) (hA : A.Nodup) (hAm : ∀ e ∈ A, ∃ k : ℕ, e = m + k)
    (hB : ∀ e ∈ B, e < m) (hD : ∀ e ∈ D, e < m) (x : ℚ) (hx : x ∈ A) :
    m + D.length - B.length + ((A.length : ℚ) + B.length - C.length - D.length - 1) / 2 ≤
      x + rl (A ++ B) (C ++ D) x := by sorry
