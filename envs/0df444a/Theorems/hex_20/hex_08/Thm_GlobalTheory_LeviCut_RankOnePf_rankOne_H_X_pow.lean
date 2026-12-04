-- Prove2me | Theorems.hex_20.hex_08.Thm_GlobalTheory_LeviCut_RankOnePf_rankOne_H_X_pow
-- name    : GlobalTheory.LeviCut.RankOnePf.rankOne_H_X_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:36:47.864364+00:00
-- url     : https://prove2.me/theorems/2008ccee-add3-5a19-8ec6-a7f38ef2fdfe
-- title:
--   Rank One Pf: rank One H X pow
-- statement:
--   The Rank One Pf construction uses the rank One H X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOneProjectorWeightZeroInvariance.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOneProjectorWeightZeroInvariance.lean#L11-L19

import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_e8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneProjectorWeightZeroInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
open GlobalTheory GlobalTheory.LeviCut
open GlobalTheory.LeviCut.RankOnePf
variable {W : Type} [AddCommGroup W] [Module ℚ W]

theorem GlobalTheory.LeviCut.RankOnePf.rankOne_H_X_pow (X H : Module.End ℚ W) (hHX : ∀ w, H (X w) = X (H w) + (2 : ℚ) • X w)
    (k : ℕ) (w : W) : H ((X ^ k) w) = (X ^ k) (H w) + ((2 * k : ℕ) : ℚ) • (X ^ k) w := by sorry
