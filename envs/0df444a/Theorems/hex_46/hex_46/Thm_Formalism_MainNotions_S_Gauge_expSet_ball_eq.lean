-- Prove2me | Theorems.hex_46.hex_46.Thm_Formalism_MainNotions_S_Gauge_expSet_ball_eq
-- name    : Formalism.MainNotions.S.Gauge.expSet_ball_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:56:54.194431+00:00
-- url     : https://prove2.me/theorems/46469204-8706-463f-bbc6-d48a1b5ce8c2
-- title:
--   Gauge: exp Set ball eq
-- statement:
--   The Gauge construction uses the exp Set ball eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SGauge.lean#L391-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SGauge.lean#L391-L403

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal Kronecker Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}

theorem Formalism.MainNotions.S.Gauge.expSet_ball_eq (ε : Fin n → Bool) (ρ : ℝ) :
    {g : Formalism.REAL.UJ ε | (uMat g : MP n) ∈ thetaExp ε '' Metric.ball 0 ρ} = expSet ε (Metric.ball (0 : gLie ε) ρ) := by sorry
