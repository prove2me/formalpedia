-- Prove2me | Theorems.hex_23.hex_02.Thm_GlobalTheory_HoweR_degW_le_of_abs_le
-- name    : GlobalTheory.HoweR.degW_le_of_abs_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:06:17.64874+00:00
-- url     : https://prove2.me/theorems/23021fee-d222-51f6-a9cb-75a14af0d04a
-- title:
--   Howe R: deg W le of abs le
-- statement:
--   The Howe R construction uses the deg W le of abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockCoinvariantKernelStableAndAdmissible.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockCoinvariantKernelStableAndAdmissible.lean#L29-L38

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_42.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweHighestWeightSupStableLeStatement
import Definitions.hex_64.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsSupCoinvariantsEqTopStatement
import Definitions.hex_4b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionsLieRationalWeightsCommuteStatement
import Definitions.hex_de.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionIsLocallyBlockUnitaryStatement
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_61.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensSpanOfKilled
import Definitions.hex_d4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoinvariantKernelStableAndAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR MvPolynomial
open GlobalTheory GlobalTheory.HoweR

theorem GlobalTheory.HoweR.degW_le_of_abs_le {p q : ℕ} (c : ℚ) (μ : Ix p q → ℚ) (B : ℚ) (hμ : ∀ a, |μ a| ≤ B) :
    degW c μ ≤ ((p + q : ℕ) : ℚ) * (B + |c|) := by sorry
