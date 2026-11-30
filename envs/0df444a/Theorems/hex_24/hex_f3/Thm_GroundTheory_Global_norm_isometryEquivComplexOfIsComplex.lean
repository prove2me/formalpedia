-- Prove2me | Theorems.hex_24.hex_f3.Thm_GroundTheory_Global_norm_isometryEquivComplexOfIsComplex
-- name    : GroundTheory.Global.norm_isometryEquivComplexOfIsComplex
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:52:42.566768+00:00
-- url     : https://prove2.me/theorems/24f3c67e-0406-522e-adf8-d9b8b5128f86
-- title:
--   Global: norm isometry Equiv Complex Of Is Complex
-- statement:
--   The Global construction uses the norm isometry Equiv Complex Of Is Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaInfinite.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaInfinite.lean#L22-L24

import Mathlib
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
open GroundTheory GroundTheory.Global
noncomputable section
open InfinitePlace InfinitePlace.Completion
variable {K : Type*} [Field K]

theorem GroundTheory.Global.norm_isometryEquivComplexOfIsComplex {w : InfinitePlace K} (hw : w.IsComplex)
    (z : w.Completion) : ‖isometryEquivComplexOfIsComplex hw z‖ = ‖z‖ := by sorry
