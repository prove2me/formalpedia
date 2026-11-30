-- Prove2me | Theorems.hex_0b.hex_2f.Thm_Formalism_RankGapBounds_WeightedMeanData_phi_bound
-- name    : Formalism.RankGapBounds.WeightedMeanData.phi_bound
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:59:34.595808+00:00
-- url     : https://prove2.me/theorems/0b2f1d8d-03ad-4ce8-ac2f-49e64000b442
-- title:
--   Weighted Mean Data: phi bound
-- statement:
--   The Weighted Mean Data construction uses the phi bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RankGapBounds/RankGapProofs/WeightedMeanData.lean#L81-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RankGapBounds/RankGapProofs/WeightedMeanData.lean#L81-L117

import Definitions.hex_32.hex_ad.Def_Formalism_RankGapBounds_MeanBoundSecondForm
import Definitions.hex_1f.hex_dd.Def_Formalism_RankGapBounds_RankGapProofs_WeightedMeanData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Real
open Formalism Formalism.RankGapBounds Formalism.RankGapBounds.WeightedMeanData
noncomputable section

theorem Formalism.RankGapBounds.WeightedMeanData.phi_bound {u H X b U : ℝ} (hu : 0 ≤ u) (hH : 0 < H) (hHX : H ≤ X * b) (hb : 0 < b)
    (hX : 0 < X) (huU : u ≤ U) :
    u * Real.log (1 + H / u) ≤ Real.log (1 + X) * (U + b) := by sorry
