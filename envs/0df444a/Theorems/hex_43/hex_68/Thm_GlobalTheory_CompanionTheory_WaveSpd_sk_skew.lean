-- Prove2me | Theorems.hex_43.hex_68.Thm_GlobalTheory_CompanionTheory_WaveSpd_sk_skew
-- name    : GlobalTheory.CompanionTheory.WaveSpd.sk_skew
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:31:01.251006+00:00
-- url     : https://prove2.me/theorems/4368b8b8-9007-5b63-97b2-e8590ddba11d
-- title:
--   Wave Spd: sk skew
-- statement:
--   The Wave Spd construction uses the sk skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasimirRightLaplacianFormula.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasimirRightLaplacianFormula.lean#L13-L22

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_25.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FderivZeroApply
import Definitions.hex_42.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdSkewEqConst
import Definitions.hex_40.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirRightLaplacianFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd

theorem GlobalTheory.CompanionTheory.WaveSpd.sk_skew {n : ℕ} (p : Ix n) : (sk p)ᴴ = -sk p := by sorry
