-- Prove2me | Theorems.hex_0b.hex_43.Thm_GlobalTheory_PeriodLimit_hf_add_left
-- name    : GlobalTheory.PeriodLimit.hf_add_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:49:15.133646+00:00
-- url     : https://prove2.me/theorems/0b432219-ebe6-52e8-a7bf-e4119cc92ee1
-- title:
--   Period Limit: hf add left
-- statement:
--   The Period Limit construction uses the hf add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscUniformHermitianBound.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscUniformHermitianBound.lean#L22-L24

import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartUniformConstantsHalfPolydisc
import Definitions.hex_e0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulInvMulPosSemidefUniformBound
import Definitions.hex_c5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurComplementBlockQuadraticLowerBound
import Definitions.hex_4f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscUniformHermitianBound
import Theorems.hex_74.hex_75.Thm_GlobalTheory_UTrans_Calc_hf_add_left
import Theorems.hex_cf.hex_a5.Thm_GlobalTheory_UTrans_PlaneRefl_hf_add_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.PeriodLimit

theorem GlobalTheory.PeriodLimit.hf_add_left {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (u u' w : Fin g → ℂ) :
    hermForm H (u + u') w = hermForm H u w + hermForm H u' w := by sorry
