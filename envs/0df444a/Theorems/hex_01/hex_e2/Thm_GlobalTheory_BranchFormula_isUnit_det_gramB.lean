-- Prove2me | Theorems.hex_01.hex_e2.Thm_GlobalTheory_BranchFormula_isUnit_det_gramB
-- name    : GlobalTheory.BranchFormula.isUnit_det_gramB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:36:56.829328+00:00
-- url     : https://prove2.me/theorems/01e20de8-35f5-5389-8e4e-73a6eedecac3
-- title:
--   Branch Formula: is Unit det gram B
-- statement:
--   The Branch Formula construction uses the is Unit det gram B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L128-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L128-L144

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
variable {K ι} [Fintype ι] [CharZero K]

theorem GlobalTheory.BranchFormula.isUnit_det_gramB (sg : ι → DomWeight n) [DecidableEq (VVIdx sg)] : IsUnit (gramB (K := K) sg).det := by sorry
