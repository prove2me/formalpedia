-- Prove2me | solution 1 for GroundTheory.Global.count_traceDualIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:15:55.794199+00:00
-- url     : https://prove2.me/submissions/24206509-6797-4ab1-9cdd-f0a20326c4ed

import Mathlib
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_eb.hex_e4.Def_GroundTheory_GlobalFields_TateThesis_TraceDualLattice
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Theorems.hex_e2.hex_39.Thm_GroundTheory_Global_coe_differentIdeal_ne_zero
import Theorems.hex_a6.hex_ab.Thm_GroundTheory_Global_traceDualIdeal_eq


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
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    FractionalIdeal.count K v (traceDualIdeal K I : FractionalIdeal (𝓞 K)⁰ K) =
      -(FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) +
        FractionalIdeal.count K v ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) :
          FractionalIdeal (𝓞 K)⁰ K)) := by
  rw [traceDualIdeal_eq, FractionalIdeal.count_inv,
    FractionalIdeal.count_mul K v I.ne_zero coe_differentIdeal_ne_zero]
end GroundTheory.Global
