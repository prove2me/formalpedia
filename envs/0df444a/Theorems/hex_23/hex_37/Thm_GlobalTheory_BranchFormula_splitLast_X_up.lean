-- Prove2me | Theorems.hex_23.hex_37.Thm_GlobalTheory_BranchFormula_splitLast_X_up
-- name    : GlobalTheory.BranchFormula.splitLast_X_up
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:48:04.497179+00:00
-- url     : https://prove2.me/theorems/23378c76-f0f6-5581-bb71-b126f9c6dee6
-- title:
--   Branch Formula: split Last X up
-- statement:
--   The Branch Formula construction uses the split Last X up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L57-L59

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
variable (K : Type) [Field K] (ι : Type) {N n : ℕ} (hN : N = n + 1)

theorem GlobalTheory.BranchFormula.splitLast_X_up (τ : ι) (a s : Fin n) :
    splitLast K ι hN (X (τ, iC hN a, iC hN s)) = C (X (τ, a, s)) := by sorry
