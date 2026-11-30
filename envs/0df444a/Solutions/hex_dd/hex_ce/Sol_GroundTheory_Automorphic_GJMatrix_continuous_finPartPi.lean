-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.continuous_finPartPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:23:28.404824+00:00
-- url     : https://prove2.me/submissions/626aa3d7-387e-4c86-8441-b6ef584c4f92

import Mathlib
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_3f.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixInfinite
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure
  Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace GroundTheory.Automorphic.GJMatrix
theorem _root_.solution : Continuous (finPartPi (K := K) (ι := ι)) :=
  continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i)
end GroundTheory.Automorphic.GJMatrix
