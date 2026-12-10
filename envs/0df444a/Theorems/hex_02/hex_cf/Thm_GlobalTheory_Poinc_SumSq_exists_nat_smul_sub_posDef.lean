-- Prove2me | Theorems.hex_02.hex_cf.Thm_GlobalTheory_Poinc_SumSq_exists_nat_smul_sub_posDef
-- name    : GlobalTheory.Poinc.SumSq.exists_nat_smul_sub_posDef
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T13:25:52.98179+00:00
-- url     : https://prove2.me/theorems/02cfd83c-3519-58aa-939b-bd50fbe5cbd0
-- title:
--   Sum Sq: exists nat smul sub pos Def
-- statement:
--   The Sum Sq construction uses the exists nat smul sub pos Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulEqSumVecMulVecSpanningFamily.lean#L11-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulEqSumVecMulVecSpanningFamily.lean#L11-L39

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulEqSumVecMulVecSpanningFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.SumSq

theorem GlobalTheory.Poinc.SumSq.exists_nat_smul_sub_posDef {ι : Type*} [Fintype ι] {G B : Matrix ι ι ℝ} (hG : G.PosDef)
    (hB : B.IsHermitian) : ∃ κ₀ : ℕ, ∀ κ : ℕ, κ₀ ≤ κ → ((κ : ℝ) • G - B).PosDef := by sorry
