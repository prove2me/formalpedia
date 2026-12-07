-- Prove2me | solution 2 for GroundTheory.Global.finiteAdelicChar_finiteAdeleSingleAdd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:34:25.987115+00:00
-- url     : https://prove2.me/submissions/b4e02eda-3d2a-4a67-8fd5-433c0a820db9

import Mathlib
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_eb.hex_e4.Def_GroundTheory_GlobalFields_TateThesis_TraceDualLattice
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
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
theorem solution (v : HeightOneSpectrum (𝓞 K))
    (w : v.adicCompletion K) :
    finiteAdelicChar K (finiteAdeleSingleAdd v w) = localAdelicChar K v w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
