-- Prove2me | Theorems.hex_1b.hex_ad.Thm_GlobalTheory_SimBound_lam_mul
-- name    : GlobalTheory.SimBound.lam_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:11:04.391148+00:00
-- url     : https://prove2.me/theorems/1badd06b-058d-573b-81c1-74b424d284fc
-- title:
--   Sim Bound: lam mul
-- statement:
--   The Sim Bound construction uses the lam mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudeFactorFormGroupBoundedOfTestSupport.lean#L146-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudeFactorFormGroupBoundedOfTestSupport.lean#L146-L148

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_af.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeFactorFormGroupBoundedOfTestSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open GlobalTheory GlobalTheory.SimBound

theorem GlobalTheory.SimBound.lam_mul {p : ℕ} [Fact p.Prime] (G : HTGroup p) (w : AwayP p) (a b : G.GAf) :
    lam G w (a * b) = lam G w a * lam G w b := by sorry
