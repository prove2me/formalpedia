-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.cosetIndicator_eq_cosetInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:23:50.735215+00:00
-- url     : https://prove2.me/submissions/b3f02aad-f912-4547-8456-4554d3ed6888

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Theorems.hex_04.hex_15.Thm_GroundTheory_Automorphic_GJMatrix_cosetInd_apply
import Theorems.hex_b4.hex_67.Thm_GroundTheory_Global_cosetIndicator_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing nonZeroDivisors Pointwise
noncomputable section
variable (K : Type*) [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {K}
namespace GroundTheory.Automorphic.GJMatrix
theorem _root_.solution (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : 𝔸ᶠ[K]) :
    cosetIndicator J a = cosetInd (idealFiniteAdeles J) a := by
  classical
  funext x
  rw [cosetIndicator_apply, cosetInd_apply]
end GroundTheory.Automorphic.GJMatrix
