-- Prove2me | Theorems.hex_41.hex_9c.Thm_GlobalTheory_BranchFormula_fockB_projVV
-- name    : GlobalTheory.BranchFormula.fockB_projVV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:23:45.127295+00:00
-- url     : https://prove2.me/theorems/419cc15e-ae18-5863-b3f0-2f2897489924
-- title:
--   Branch Formula: fock B proj VV
-- statement:
--   The Branch Formula construction uses the fock B proj VV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L146-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L146-L172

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

theorem GlobalTheory.BranchFormula.fockB_projVV (sg : ι → DomWeight n) (F : Pol K ι n) {y : Pol K ι n} (hy : y ∈ VV K sg) :
    fockB (projVV sg F : Pol K ι n) y = fockB F y := by sorry
