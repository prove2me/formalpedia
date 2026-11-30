-- Prove2me | solution 1 for GroundTheory.Global.integrable_infiniteZetaBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:10:51.528458+00:00
-- url     : https://prove2.me/submissions/24388000-6b64-493d-a47d-608766391fb1

import Mathlib
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
import Theorems.hex_da.hex_0c.Thm_GroundTheory_Global_integrable_placeZetaBound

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
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution {σ : ℝ} (hσ : 1 ≤ σ) {k : ℕ} (hk : 2 * σ + 2 < k) :
    Integrable (infiniteZetaBound (K := K) σ k) (infiniteIdeleMeasure K) := by
  have h := Integrable.fintype_prod_dep (𝕜 := ℝ) (f := fun w : InfinitePlace K ↦ placeZetaBound w σ k)
    (μ := fun w ↦ infinitePlaceUnitsMeasure w) fun w ↦ integrable_placeZetaBound w hσ hk
  rw [infiniteIdeleMeasure]
  refine (integrable_map_equiv (infiniteUnitsEquiv K).symm.toHomeomorph.toMeasurableEquiv _).2 ?_
  exact h
end GroundTheory.Global
