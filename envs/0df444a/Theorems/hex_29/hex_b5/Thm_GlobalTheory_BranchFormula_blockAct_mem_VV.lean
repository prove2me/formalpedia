-- Prove2me | Theorems.hex_29.hex_b5.Thm_GlobalTheory_BranchFormula_blockAct_mem_VV
-- name    : GlobalTheory.BranchFormula.blockAct_mem_VV
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:36:42.685406+00:00
-- url     : https://prove2.me/theorems/29b56555-9b4a-53e5-b114-e53e255bf00f
-- title:
--   Branch Formula: block Act mem VV
-- statement:
--   The Branch Formula construction uses the block Act mem VV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L183-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L183-L186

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
omit [CharZero K]

theorem GlobalTheory.BranchFormula.blockAct_mem_VV (sg : ι → DomWeight n) (U : ι → Matrix (Fin n) (Fin n) K) {F : Pol K ι n} (hF : F ∈ VV K sg) :
    Formalism.GradedWeylDivisibility.blockAct K U F ∈ VV K sg := by sorry
