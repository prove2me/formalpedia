-- Prove2me | Theorems.hex_02.hex_54.Thm_GlobalTheory_T_sum_rank_one_integral_rescaling
-- name    : GlobalTheory.T.sum_rank_one_integral_rescaling
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T21:13:58.867499+00:00
-- url     : https://prove2.me/theorems/0254287b-6f32-53d6-ae0c-7885e1f938cd
-- title:
--   T: sum rank one integral rescaling
-- statement:
--   The T construction uses the sum rank one integral rescaling property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SumRankOneIntegralRescalingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SumRankOneIntegralRescalingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumRankOneIntegralRescaling
import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumRankOneIntegralRescalingStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_rank_one_integral_rescaling : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (X : Data E N) (d : ℕ) (ξ : Fin d → Fin N → E) (t : Fin d → E), (∀ j, cc (t j) = t j) → ∃ (k : ℕ) (ξ' : Fin d → Fin N → E) (s : Fin d → E), 0 < k ∧ (∀ j, ξ' j ∈ X.Λ) ∧ (∀ j, ∃ a : E, ξ' j = a • ξ j) ∧ (∀ j, cc (s j) = s j) ∧ (∀ j, IsIntegral ℤ (s j)) ∧ (k : E) • (∑ j, (t j * X.κ0) • rk1 X.Gm (ξ j) (ξ j)) = ∑ j, (X.m * s j * X.κ0) • rk1 X.Gm (ξ' j) (ξ' j) := by sorry
