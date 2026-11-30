-- Prove2me | Theorems.hex_3f.hex_04.Thm_GlobalTheory_DegAsm_parith_const
-- name    : GlobalTheory.DegAsm.parith_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:46:00.098847+00:00
-- url     : https://prove2.me/theorems/3f0455ad-fe6d-5aa6-9ade-c299a182b9cd
-- title:
--   Deg Asm: parith const
-- statement:
--   The Deg Asm construction uses the parith const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPairBdMulDatBdLe.lean#L105-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPairBdMulDatBdLe.lean#L105-L138

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PairBdNonneg
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_c5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPairBdMulDatBdLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm

theorem GlobalTheory.DegAsm.parith_const (r f : ℕ) (hr : 1 ≤ r) (hf : 1 ≤ f) (b w c : ℝ) (hb : 2 ≤ b) (hw : 1 ≤ w) (hwb : w ≤ b)
    (hc : c ≤ 4 * r) (hfb : (f : ℝ) ≤ b ^ (2 * r)) :
    2 + 2 * ((20 * (f : ℝ) * w ^ 2) ^ (2 * (f : ℝ) * (6 + c)) * w ^ f) ≤ (b ^ (r ^ 2 * f)) ^ 183 := by sorry
