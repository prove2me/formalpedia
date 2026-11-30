-- Prove2me | solution 1 for GroundTheory.Global.one_le_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:49:30.414852+00:00
-- url     : https://prove2.me/submissions/264758ab-2987-40f0-b29d-f66ad154833d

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
namespace GroundTheory.Global
theorem _root_.solution (w : InfinitePlace K) : (1 : ℝ) ≤ w.mult := by
  unfold InfinitePlace.mult
  split_ifs <;> norm_num
end GroundTheory.Global
