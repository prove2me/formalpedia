-- Prove2me | Theorems.hex_14.hex_2c.Thm_GlobalTheory_T_integral_product_fubini_complex_line
-- name    : GlobalTheory.T.integral_product_fubini_complex_line
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:27:18.061738+00:00
-- url     : https://prove2.me/theorems/142c10ff-14c6-5e2b-ae15-4df934aebb1d
-- title:
--   T: integral product fubini complex line
-- statement:
--   The T construction uses the integral product fubini complex line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralProductFubiniComplexLineStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralProductFubiniComplexLineStatement.lean#L10-L11

import Mathlib
import Definitions.hex_48.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralProductFubiniComplexLine
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_d9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralProductFubiniComplexLineStatement
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_product_fubini_complex_line : ∀ f : V (1 + 1) → ℝ, Integrable f → ∫ x, f x = ∫ w : ℂ, ∫ v : V 1, f (appendV 1 1 (v, EuclideanSpace.single 0 w)) := by sorry
