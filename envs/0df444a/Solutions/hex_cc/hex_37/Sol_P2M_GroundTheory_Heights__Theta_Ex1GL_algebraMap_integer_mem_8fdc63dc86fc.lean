-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_Ex1GL_algebraMap_integer_mem_8fdc63dc86fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:28:23.15574+00:00
-- url     : https://prove2.me/submissions/dcc2d9b3-bda2-4ded-b38a-2ddc1c6cfb06

import Mathlib
import Definitions.hex_81.hex_4e.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_IsSelfDualAtLatticeAtStd
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_a0.hex_c8.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_AlgebraMapFMemLocIntegers
import Theorems.hex_a0.hex_07.Thm_P2M_GroundTheory_Heights__Theta_Ex1GL_algebraMap_mem_iff_1adbb2977cbf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open Module Matrix NumberField IsDedekindDomain TensorProduct GroundTheory.Automorphic
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Theta.Ex1GL
variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable (v : HeightOneSpectrum (𝓞 F))
namespace GroundTheory.Heights₂.Theta.Ex1GL
theorem _root_.solution (c : 𝓞 F) :
    algebraMap F (v.adicCompletion F) (c : F) ∈ v.adicCompletionIntegers F := by
  rw [algebraMap_mem_iff]
  exact HeightOneSpectrum.valuation_le_one v c
end GroundTheory.Heights₂.Theta.Ex1GL
