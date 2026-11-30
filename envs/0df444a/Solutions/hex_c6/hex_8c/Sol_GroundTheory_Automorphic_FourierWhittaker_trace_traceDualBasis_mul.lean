-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.trace_traceDualBasis_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:08:20.380822+00:00
-- url     : https://prove2.me/submissions/f78f5fcf-0265-4e9a-b3e8-9c5ffc168afa

import Mathlib
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
import Definitions.hex_03.hex_9b.Def_GroundTheory_GlobalFields_TateThesis_LatticePoisson
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain
  Module
open scoped NumberField.AdeleRing FourierTransform
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (i j : BIdx K) :
    Algebra.trace ℚ K (traceDualBasis K i * integralBasis K j) = if j = i then 1 else 0 := by
  rw [← Algebra.traceForm_apply, traceDualBasis, LinearMap.BilinForm.apply_dualBasis_left]
end GroundTheory.Automorphic.FourierWhittaker
