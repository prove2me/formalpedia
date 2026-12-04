-- Prove2me | solution 1 for GroundTheory.Global.finiteAdeleMeasure_idealFiniteAdeles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:00:21.577589+00:00
-- url     : https://prove2.me/submissions/8d9a8698-a109-4d72-a09d-ef49543bf108

import Mathlib
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_cb.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_FiniteAdeleScaling
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Theorems.hex_04.hex_d4.Thm_GroundTheory_Global_idealFiniteAdeles_eq_smul
import Theorems.hex_35.hex_a5.Thm_GroundTheory_Global_coe_finprod_nnnorm_idealIdele
import Theorems.hex_1a.hex_9d.Thm_GroundTheory_Global_finiteAdeleMeasure_integralFiniteAdeles
import Theorems.hex_a1.hex_f4.Thm_GroundTheory_Global_finiteAdeleMeasure_smul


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
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
namespace GroundTheory.Global
theorem _root_.solution :
    finiteAdeleMeasure K (idealFiniteAdeles I) =
      ENNReal.ofReal ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ))⁻¹ *
        ((NNReal.sqrt ‖discr K‖₊)⁻¹ : ℝ≥0) := by
  rw [idealFiniteAdeles_eq_smul, finiteAdeleMeasure_smul, finiteAdeleMeasure_integralFiniteAdeles,
    ← ENNReal.ofReal_coe_nnreal, coe_finprod_nnnorm_idealIdele]
end GroundTheory.Global
