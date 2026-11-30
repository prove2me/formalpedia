-- Prove2me | solution 1 for GroundTheory.Global.integrable_zetaBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:18.664282+00:00
-- url     : https://prove2.me/submissions/dadf0fc2-310c-4a83-b363-d65312435949

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_f7.hex_af.Def_GroundTheory_GlobalFields_TateThesis_GlobalZeta
import Theorems.hex_07.hex_5b.Thm_GroundTheory_Global_integrable_finiteZetaBound
import Theorems.hex_f4.hex_70.Thm_GroundTheory_Global_integrable_infiniteZetaBound
import Theorems.hex_cb.hex_dc.Thm_GroundTheory_Global_measurePreserving_prodEquiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding Metric
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap nonZeroDivisors Classical
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution {σ : ℝ} (hσ : 1 < σ) {k : ℕ} (hk : 2 * σ + 2 < k)
    (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Integrable (fun x : IdeleGroup K ↦
      infiniteZetaBound σ k (toInfinite K x) * finiteZetaBound L σ (toFinite K x))
      (ideleMeasure K) := by
  have h := (integrable_infiniteZetaBound (K := K) hσ.le hk).mul_prod
    (integrable_finiteZetaBound L hσ)
  exact ((measurePreserving_prodEquiv K).integrable_comp_emb
    (prodEquiv K).toHomeomorph.measurableEmbedding).2 h
end GroundTheory.Global
