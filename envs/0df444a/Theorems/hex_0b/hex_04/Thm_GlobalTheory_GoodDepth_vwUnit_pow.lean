-- Prove2me | Theorems.hex_0b.hex_04.Thm_GlobalTheory_GoodDepth_vwUnit_pow
-- name    : GlobalTheory.GoodDepth.vwUnit_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:03:37.915448+00:00
-- url     : https://prove2.me/theorems/0b046859-b6b0-417a-8167-f56bafefde91
-- title:
--   Good Depth: vw Unit pow
-- statement:
--   The Good Depth construction uses the vw Unit pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormalizedLatticeExponentEqRoundedDepthGoodPlace.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormalizedLatticeExponentEqRoundedDepthGoodPlace.lean#L24-L30

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_c0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalizedLatticeExponentEqRoundedDepthGoodPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.GoodDepth
open Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {K : Type} [Field K] [NumberField K] [StarRing K] (v : HeightOneSpectrum (𝓞 K))

theorem GlobalTheory.GoodDepth.vwUnit_pow {x : K} (hx : x ≠ 0 ∧ Formalism.DivisionValues.vw v x = 0) (n : ℕ) :
    x ^ n ≠ 0 ∧ Formalism.DivisionValues.vw v (x ^ n) = 0 := by sorry
