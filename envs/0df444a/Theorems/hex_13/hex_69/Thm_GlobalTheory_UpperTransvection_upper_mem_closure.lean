-- Prove2me | Theorems.hex_13.hex_69.Thm_GlobalTheory_UpperTransvection_upper_mem_closure
-- name    : GlobalTheory.UpperTransvection.upper_mem_closure
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T13:10:44.173684+00:00
-- url     : https://prove2.me/theorems/1369e7d4-3bf6-5386-9e30-dd9f0803b30e
-- title:
--   Upper Transvection: upper mem closure
-- statement:
--   The Upper Transvection construction uses the upper mem closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneAddStrictUpperMemClosureTransvection.lean#L7-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneAddStrictUpperMemClosureTransvection.lean#L7-L95

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_34.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddStrictUpperMemClosureTransvection
import Theorems.hex_d5.hex_cd.Thm_GlobalTheory_LiftsToDetOne_transvection
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
open GlobalTheory GlobalTheory.UpperTransvection

theorem GlobalTheory.UpperTransvection.upper_mem_closure (R : Type) [CommRing R] (N : ℕ) (c : Matrix (Fin N) (Fin N) R)
    (hc : ∀ a b, b ≤ a → c a b = 0) :
    1 + c ∈ Submonoid.closure
      {M | ∃ (a b : Fin N) (r : R), a ≠ b ∧ M = Matrix.transvection a b r} := by sorry
