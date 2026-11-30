-- Prove2me | Theorems.hex_15.hex_7f.Thm_Formalism_MainNotions_S_Gauge_toUJ_uMat
-- name    : Formalism.MainNotions.S.Gauge.toUJ_uMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:09:26.464813+00:00
-- url     : https://prove2.me/theorems/157f8be2-7b94-5fe7-be07-edf118f7cc79
-- title:
--   Gauge: to UJ u Mat
-- statement:
--   The Gauge construction uses the to UJ u Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SGauge.lean#L243-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SGauge.lean#L243-L245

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

theorem Formalism.MainNotions.S.Gauge.toUJ_uMat {ε : Fin n → Bool} {M : Matrix (Fin n) (Fin n) ℂ} (h : ∃ g : Formalism.REAL.UJ ε, uMat g = M) :
    uMat (toUJ ε M) = M := by sorry
