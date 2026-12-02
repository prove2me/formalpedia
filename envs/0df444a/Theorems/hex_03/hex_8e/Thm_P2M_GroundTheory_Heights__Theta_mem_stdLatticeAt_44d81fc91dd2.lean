-- Prove2me | Theorems.hex_03.hex_8e.Thm_P2M_GroundTheory_Heights__Theta_mem_stdLatticeAt_44d81fc91dd2
-- name    : P2M_GroundTheory_Heights__Theta_mem_stdLatticeAt_44d81fc91dd2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T15:24:03.399491+00:00
-- url     : https://prove2.me/theorems/038e9ac2-dfc3-5afd-9b37-87419880f6b7
-- title:
--   P2 M Ground Theory Heights  Theta mem std Lattice At 44d81fc91dd2: P2 M Ground Theory Heights  Theta mem std Lattice At 44d81fc91dd2
-- statement:
--   The P2 M Ground Theory Heights  Theta mem std Lattice At 44d81fc91dd2 construction uses the P2 M Ground Theory Heights  Theta mem std Lattice At 44d81fc91dd2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/IsSelfDualAtLatticeAtStd.lean#L161-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/IsSelfDualAtLatticeAtStd.lean#L161-L162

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

theorem P2M_GroundTheory_Heights__Theta_mem_stdLatticeAt_44d81fc91dd2 {M : ℕ} {x : Fin M → v.adicCompletion F ⊗[F] E} :
    x ∈ stdLatticeAt v M ↔ ∀ i, x i ∈ locIntegers F E v := by sorry

alias «GroundTheory».«Heights₂».«Theta».«mem_stdLatticeAt» := P2M_GroundTheory_Heights__Theta_mem_stdLatticeAt_44d81fc91dd2
