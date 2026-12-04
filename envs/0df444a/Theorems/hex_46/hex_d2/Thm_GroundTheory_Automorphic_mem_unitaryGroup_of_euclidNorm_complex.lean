-- Prove2me | Theorems.hex_46.hex_d2.Thm_GroundTheory_Automorphic_mem_unitaryGroup_of_euclidNorm_complex
-- name    : GroundTheory.Automorphic.mem_unitaryGroup_of_euclidNorm_complex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:17.970253+00:00
-- url     : https://prove2.me/theorems/46d22831-53e0-531c-bd5b-c77534aa1a4d
-- title:
--   Automorphic: mem unitary Group of euclid Norm complex
-- statement:
--   The Automorphic construction uses the mem unitary Group of euclid Norm complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L98-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L98-L115

import Mathlib
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix MeasureTheory Topology Filter
open scoped NumberField.AdeleRing ContDiff Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}

theorem GroundTheory.Automorphic.mem_unitaryGroup_of_euclidNorm_complex {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : ∀ z : Fin n → ℂ, Reduction.euclidNorm (z ᵥ* U) = Reduction.euclidNorm z) :
    U ∈ unitaryGroup (Fin n) ℂ := by sorry
