-- Prove2me | Theorems.hex_23.hex_86.Thm_GlobalTheory_RayOnto_exists_finset_containsRayField
-- name    : GlobalTheory.RayOnto.exists_finset_containsRayField
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:09:09.097777+00:00
-- url     : https://prove2.me/theorems/23860f8e-77fd-5bde-91d8-3972948e1ad4
-- title:
--   Ray Onto: exists finset contains Ray Field
-- statement:
--   The Ray Onto construction uses the exists finset contains Ray Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsFinsetContainsRayField.lean#L36-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsFinsetContainsRayField.lean#L36-L77

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_2b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContainsRayFieldOfRay
import Definitions.hex_4f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFinsetContainsRayField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.Mem
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RayOnto

theorem GlobalTheory.RayOnto.exists_finset_containsRayField : GlobalTheory.NT.RayField → ∀ (P : Pre) (M : ℕ), M ≠ 0 → ∃ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) ∧ ∀ (L : Type) [Field L] [NumberField L] (σ : L →+* ℂ) (φ : P.host.K →+* L), σ.comp φ = P.host.φ₀.comp (algebraMap P.host.K P.host.E) → (∀ z ∈ S, ∃ x, σ x = z) → GlobalTheory.IndefiniteRowSideFullHecke.RayFieldTheta.ContainsRayField φ M := by sorry
