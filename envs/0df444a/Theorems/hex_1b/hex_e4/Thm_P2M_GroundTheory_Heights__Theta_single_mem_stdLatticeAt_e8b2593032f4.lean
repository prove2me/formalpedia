-- Prove2me | Theorems.hex_1b.hex_e4.Thm_P2M_GroundTheory_Heights__Theta_single_mem_stdLatticeAt_e8b2593032f4
-- name    : P2M_GroundTheory_Heights__Theta_single_mem_stdLatticeAt_e8b2593032f4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T15:24:20.115511+00:00
-- url     : https://prove2.me/theorems/1be4c9f0-8727-5a4b-9d99-8d28150a5219
-- title:
--   P2 M Ground Theory Heights  Theta single mem std Lattice At e8b2593032f4: P2 M Ground Theory Heights  Theta single mem std Lattice At e8b2593032f4
-- statement:
--   The P2 M Ground Theory Heights  Theta single mem std Lattice At e8b2593032f4 construction uses the P2 M Ground Theory Heights  Theta single mem std Lattice At e8b2593032f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/IsSelfDualAtLatticeAtStd.lean#L164-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/IsSelfDualAtLatticeAtStd.lean#L164-L169

import Mathlib
import Definitions.hex_5d.hex_76.Def_GroundTheory_AutomorphicForms_HermitianExistence
import Definitions.hex_58.hex_15.Def_GroundTheory_AutomorphicForms_HermitianOrthogonal
import Definitions.hex_81.hex_4e.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_IsSelfDualAtLatticeAtStd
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
variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable (v : HeightOneSpectrum (𝓞 F))

theorem P2M_GroundTheory_Heights__Theta_single_mem_stdLatticeAt_e8b2593032f4 {M : ℕ} (i : Fin M) :
    Pi.single i 1 ∈ stdLatticeAt (E := E) v M := by sorry

alias «GroundTheory».«Heights₂».«Theta».«single_mem_stdLatticeAt» := P2M_GroundTheory_Heights__Theta_single_mem_stdLatticeAt_e8b2593032f4
