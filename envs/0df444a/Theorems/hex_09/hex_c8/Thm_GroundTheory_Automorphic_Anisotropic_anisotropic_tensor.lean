-- Prove2me | Theorems.hex_09.hex_c8.Thm_GroundTheory_Automorphic_Anisotropic_anisotropic_tensor
-- name    : GroundTheory.Automorphic.Anisotropic.anisotropic_tensor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:42:23.239196+00:00
-- url     : https://prove2.me/theorems/09c8f9ea-11a6-5933-bdad-f80d2cb960f4
-- title:
--   Anisotropic: anisotropic tensor
-- statement:
--   The Anisotropic construction uses the anisotropic tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Anisotropic.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Anisotropic.lean#L39-L45

import Mathlib
import Definitions.hex_2e.hex_6b.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryCompact
import Definitions.hex_41.hex_65.Def_GroundTheory_AutomorphicForms_AnisotropicDivisionCompact
import Definitions.hex_6b.hex_c0.Def_GroundTheory_AutomorphicForms_Anisotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)

theorem GroundTheory.Automorphic.Anisotropic.anisotropic_tensor (haniso : ∀ x : ι → E, (fun i => conj K E (x i)) ⬝ᵥ (H *ᵥ x) = 0 → x = 0) :
    ∀ ξ : ι → K ⊗[K] E, hermValue K H K ξ = 0 → ξ = 0 := by sorry
