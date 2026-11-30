-- Prove2me | Theorems.hex_09.hex_3d.Thm_Formalism_MainNotions_S_Gauge_volume_ball_gLie
-- name    : Formalism.MainNotions.S.Gauge.volume_ball_gLie
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:59:11.699646+00:00
-- url     : https://prove2.me/theorems/093dfb16-52d8-4d93-874d-2920b2811e04
-- title:
--   Gauge: volume ball g Lie
-- statement:
--   The Gauge construction uses the volume ball g Lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SGauge.lean#L405-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SGauge.lean#L405-L410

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

theorem Formalism.MainNotions.S.Gauge.volume_ball_gLie (ε : Fin n → Bool) (ρ : ℝ) :
    volume (Metric.ball (0 : gLie ε) ρ) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (dimL ε))) ρ) := by sorry
