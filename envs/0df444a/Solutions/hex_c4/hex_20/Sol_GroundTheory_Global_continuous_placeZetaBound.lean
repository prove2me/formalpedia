-- Prove2me | solution 1 for GroundTheory.Global.continuous_placeZetaBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:49:11.048105+00:00
-- url     : https://prove2.me/submissions/18127321-bd9c-42a4-a851-dd34a5e82061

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
theorem _root_.solution (w : InfinitePlace K) {σ : ℝ} (hσ : 0 ≤ σ) (k : ℕ) :
    Continuous fun z : w.Completion ↦ ‖z‖ ^ ((w.mult : ℝ) * σ) / (1 + ‖z‖) ^ k :=
  (continuous_norm.rpow_const fun _ ↦ Or.inr (mul_nonneg (Nat.cast_nonneg _) hσ)).div
    ((continuous_const.add continuous_norm).pow k) fun _ ↦ by positivity
end GroundTheory.Global
