-- Prove2me | Theorems.hex_2a.hex_2f.Thm_P2M_GlobalTheory_T_mul_lintegral_rpow_le_of_shell_bound__ed42bd9ab8b6
-- name    : P2M_GlobalTheory_T_mul_lintegral_rpow_le_of_shell_bound__ed42bd9ab8b6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:08:14.25028+00:00
-- url     : https://prove2.me/theorems/2a2fc0a4-02aa-50dc-86e4-fc242dc3dd2b
-- title:
--   P2 M Global Theory T mul lintegral rpow le of shell bound  ed42bd9ab8b6: P2 M Global Theory T mul lintegral rpow le of shell bound  ed42bd9ab8b6
-- statement:
--   The P2 M Global Theory T mul lintegral rpow le of shell bound  ed42bd9ab8b6 construction uses the P2 M Global Theory T mul lintegral rpow le of shell bound  ed42bd9ab8b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulLintegralRpowLeOfShellBoundStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulLintegralRpowLeOfShellBoundStatement.lean#L8-L9

import Mathlib
import Definitions.hex_11.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulLintegralRpowLeOfShellBound
import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_fd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulLintegralRpowLeOfShellBoundStatement
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.ResLine
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_mul_lintegral_rpow_le_of_shell_bound__ed42bd9ab8b6 : ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (h : X → ℝ) (d : ℝ) (B : ℝ≥0∞), Measurable h → (∀ x, 0 < h x) → 0 < d → (∀ j : ℕ, μ {x | Real.exp (-(j + 1 : ℝ)) < h x ∧ h x ≤ Real.exp (-(j : ℝ))} ≤ B * ENNReal.ofReal (Real.exp (d * j))) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ENNReal.ofReal ε * ∫⁻ x, (if h x ≤ 1 then ENNReal.ofReal (h x ^ (d + ε)) else 0) ∂μ ≤ 2 * B := by sorry

alias «GlobalTheory».«T».«mul_lintegral_rpow_le_of_shell_bound'» := P2M_GlobalTheory_T_mul_lintegral_rpow_le_of_shell_bound__ed42bd9ab8b6
