-- Prove2me | Theorems.hex_14.hex_0e.Thm_P2M_GroundTheory_Heights__Theta_Ex1GL_inv_mem_of_notMem_c116b70a2325
-- name    : P2M_GroundTheory_Heights__Theta_Ex1GL_inv_mem_of_notMem_c116b70a2325
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T15:25:38.096274+00:00
-- url     : https://prove2.me/theorems/140ed2c1-ae2a-5fb5-aac6-b4fd2f151072
-- title:
--   P2 M Ground Theory Heights  Theta Ex1 GL inv mem of not Mem c116b70a2325: P2 M Ground Theory Heights  Theta Ex1 GL inv mem of not Mem c116b70a2325
-- statement:
--   The P2 M Ground Theory Heights  Theta Ex1 GL inv mem of not Mem c116b70a2325 construction uses the P2 M Ground Theory Heights  Theta Ex1 GL inv mem of not Mem c116b70a2325 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/AlgebraMapFMemLocIntegers.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/AlgebraMapFMemLocIntegers.lean#L42-L48

import Mathlib
import Definitions.hex_81.hex_4e.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_IsSelfDualAtLatticeAtStd
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_a0.hex_c8.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_AlgebraMapFMemLocIntegers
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
  [Algebra.IsQuadraticExtension F E] (v : HeightOneSpectrum (𝓞 F))

theorem P2M_GroundTheory_Heights__Theta_Ex1GL_inv_mem_of_notMem_c116b70a2325 {c : 𝓞 F} (hc : c ∉ v.asIdeal) :
    (algebraMap F (v.adicCompletion F) (c : F))⁻¹ ∈ v.adicCompletionIntegers F := by sorry

alias «GroundTheory».«Heights₂».«Theta».«Ex1GL».«inv_mem_of_notMem» := P2M_GroundTheory_Heights__Theta_Ex1GL_inv_mem_of_notMem_c116b70a2325
