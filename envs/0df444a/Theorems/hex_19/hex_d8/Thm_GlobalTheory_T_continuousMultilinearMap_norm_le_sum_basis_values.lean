-- Prove2me | Theorems.hex_19.hex_d8.Thm_GlobalTheory_T_continuousMultilinearMap_norm_le_sum_basis_values
-- name    : GlobalTheory.T.continuousMultilinearMap_norm_le_sum_basis_values
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:04:49.883516+00:00
-- url     : https://prove2.me/theorems/19d86dc3-63f9-5d9a-90e3-f97856016aba
-- title:
--   T: continuous Multilinear Map norm le sum basis values
-- statement:
--   The T construction uses the continuous Multilinear Map norm le sum basis values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousMultilinearMapNormLeSumBasisValuesStatement.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousMultilinearMapNormLeSumBasisValuesStatement.lean#L11-L14

import Mathlib
import Definitions.hex_64.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMultilinearMapNormLeSumBasisValues
import Mathlib
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_d1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMultilinearMapNormLeSumBasisValuesStatement
import Theorems.hex_e8.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_cs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuousMultilinearMap_norm_le_sum_basis_values : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : Type) [Fintype ι] (b : Module.Basis ι ℝ E) (j : ℕ),
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℂ,
      ‖M‖ ≤ K * ∑ cs : Fin j → ι, ‖M (fun r => b (cs r))‖ := by sorry
