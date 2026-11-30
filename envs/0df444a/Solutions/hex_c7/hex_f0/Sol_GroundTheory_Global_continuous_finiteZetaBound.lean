-- Prove2me | solution 1 for GroundTheory.Global.continuous_finiteZetaBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:16:53.988567+00:00
-- url     : https://prove2.me/submissions/7ab9766f-3eb4-4e76-8b40-42b929a94ec3

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Theorems.hex_7b.hex_84.Thm_GroundTheory_Global_continuous_of_forall_mul_eq
import Theorems.hex_9e.hex_1f.Thm_GroundTheory_Global_finiteZetaBound_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup WithZero
namespace GroundTheory.Global
theorem _root_.solution (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (σ : ℝ) :
    Continuous (finiteZetaBound L σ) :=
  continuous_of_forall_mul_eq (isOpen_finiteIntegralUnits K) fun b _ hw ↦
    finiteZetaBound_mul L σ b hw
end GroundTheory.Global
