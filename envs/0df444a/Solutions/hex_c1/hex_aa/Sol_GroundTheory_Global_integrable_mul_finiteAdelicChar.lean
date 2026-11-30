-- Prove2me | solution 1 for GroundTheory.Global.integrable_mul_finiteAdelicChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:42:07.679129+00:00
-- url     : https://prove2.me/submissions/7be6fa61-844e-4819-bb73-4252bd63b399

import Mathlib
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Theorems.hex_66.hex_70.Thm_GroundTheory_Global_continuous_finiteAdelicChar_mul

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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
  Topology Filter
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution {f : 𝔸ᶠ[K] → ℂ} (hf : Integrable f (finiteAdeleMeasure K))
    (y : 𝔸ᶠ[K]) :
    Integrable (fun x ↦ f x * (finiteAdelicChar K (x * y) : ℂ)) (finiteAdeleMeasure K) :=
  hf.mono (hf.1.mul (continuous_finiteAdelicChar_mul y).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by rw [norm_mul, Circle.norm_coe, mul_one])
end GroundTheory.Global
