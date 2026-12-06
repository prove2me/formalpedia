-- Prove2me | Theorems.hex_0a.hex_b5.Thm_GlobalTheory_PsType_ClearBlock_val_det_eq_one
-- name    : GlobalTheory.PsType.ClearBlock.val_det_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:23:40.440737+00:00
-- url     : https://prove2.me/theorems/0ab5f135-1d77-5e30-81dc-22685e7f3242
-- title:
--   Clear Block: val det eq one
-- statement:
--   The Clear Block construction uses the val det eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsStripClearingUpperRightPrincipalSeriesCong.lean#L30-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsStripClearingUpperRightPrincipalSeriesCong.lean#L30-L66

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_12.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDetBlocks
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupInvMemStatement
import Definitions.hex_8d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupMulClosedStatement
import Definitions.hex_3e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsStripClearingUpperRightPrincipalSeriesCong
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType Matrix
open GlobalTheory GlobalTheory.PsType GlobalTheory.PsType.ClearBlock
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PsType.ClearBlock.val_det_eq_one {n r : ℕ} {M M' : Matrix (Fin n) (Fin n) k}
    (hM : ∀ i j, valuation k (M i j) ≤ 1) (hM' : ∀ i j, valuation k (M' i j) ≤ 1)
    (hsame : ∀ i j : Fin n, ((i : ℕ) < r ↔ (j : ℕ) < r) → M i j = M' i j)
    (hur : ∀ i j : Fin n, (i : ℕ) < r → r ≤ (j : ℕ) → valuation k (M i j) < 1)
    (hur' : ∀ i j : Fin n, (i : ℕ) < r → r ≤ (j : ℕ) → valuation k (M' i j) < 1)
    (hd : valuation k M.det = 1) : valuation k M'.det = 1 := by sorry
