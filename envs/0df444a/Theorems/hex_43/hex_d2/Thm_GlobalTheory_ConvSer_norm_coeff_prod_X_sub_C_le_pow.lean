-- Prove2me | Theorems.hex_43.hex_d2.Thm_GlobalTheory_ConvSer_norm_coeff_prod_X_sub_C_le_pow
-- name    : GlobalTheory.ConvSer.norm_coeff_prod_X_sub_C_le_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:58:28.368898+00:00
-- url     : https://prove2.me/theorems/43d2fe4e-8f1b-41a4-92ea-56c2af71d28c
-- title:
--   Conv Ser: norm coeff prod X sub C le pow
-- statement:
--   The Conv Ser construction uses the norm coeff prod X sub C le pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIntegralCoeffInterpolationBivariateSeries.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIntegralCoeffInterpolationBivariateSeries.lean#L9-L18

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_71.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffProdXSubCNormLe
import Definitions.hex_77.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralCoeffInterpolationBivariateSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer Polynomial
open GlobalTheory GlobalTheory.ConvSer

theorem GlobalTheory.ConvSer.norm_coeff_prod_X_sub_C_le_pow {K : Type} [NormedField K] [IsUltrametricDist K]
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (S : Finset K) (hS : ∀ x ∈ S, ‖x‖ ≤ θ) (a : ℕ) :
    ‖(∏ x ∈ S, (X - C x) : K[X]).coeff a‖ ≤ θ ^ (S.card - a) := by sorry
