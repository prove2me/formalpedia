-- Prove2me | solution 1 for GroundTheory.Global.addHaar_smul_finiteAdeleRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:52.428418+00:00
-- url     : https://prove2.me/submissions/dbaf8c7f-7647-46e0-b1ed-003fa77cc3c0

import Mathlib
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_cb.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_FiniteAdeleScaling
import Theorems.hex_a5.hex_1e.Thm_GroundTheory_Global_distribHaarChar_finiteAdeleRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain MeasureTheory Measure
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (μ : Measure 𝔸ᶠ[K]) [μ.IsAddHaarMeasure] [μ.Regular]
    (u : (𝔸ᶠ[K])ˣ) (E : Set 𝔸ᶠ[K]) :
    μ (u • E) = (∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(u : 𝔸ᶠ[K]) v‖₊ : ℝ≥0) * μ E := by
  rw [← distribHaarChar_finiteAdeleRing, distribHaarChar_mul]
end GroundTheory.Global
