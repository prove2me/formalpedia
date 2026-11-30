-- Prove2me | Theorems.hex_2c.hex_31.Thm_GlobalTheory_FlatLift_projective_reduction_of_flat_lift
-- name    : GlobalTheory.FlatLift.projective_reduction_of_flat_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:59:54.935833+00:00
-- url     : https://prove2.me/theorems/2c31b696-9ecd-439c-ae88-e81728b9e9bc
-- title:
--   Flat Lift: projective reduction of flat lift
-- statement:
--   The Flat Lift construction uses the projective reduction of flat lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveReductionOfFlatLift.lean#L32-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveReductionOfFlatLift.lean#L32-L57

import Mathlib
import Definitions.hex_46.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfPrincipalMaximalIdealOfKerSmulLeStatement
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationMaximalIdealEqSpanNilpotentArtinianStatement
import Definitions.hex_82.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizedModuleMemAnnSpanSmulTopStatement
import Definitions.hex_93.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerSmulLeIdealSmulOfFreeStatement
import Definitions.hex_1d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalUniformiserAbovePrimeStatement
import Definitions.hex_82.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedFieldTensorIntFiniteReducedStatement
import Definitions.hex_ef.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedQuotTensorOfReducedModPStatement
import Definitions.hex_f3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnihilatorLiftOfMulEqPStatement
import Definitions.hex_41.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfSurjectiveTensorSemilinearStatement
import Definitions.hex_0a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveReductionOfFlatLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlatLift

theorem GlobalTheory.FlatLift.projective_reduction_of_flat_lift : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] (Λ : Type) [CommRing Λ] (k : Type) [Field k] (π : Λ →+* k), Function.Surjective π → RingHom.ker π = Ideal.span {(p : Λ)} → (p : Λ) ^ 2 = 0 → (∀ x : Λ, (p : Λ) * x = 0 → x ∈ Ideal.span {(p : Λ)}) → ∀ (M : Type 1) [AddCommGroup M] [Module Λ M] [Module (Λ ⊗[ℤ] 𝓞 F) M] [IsScalarTower Λ (Λ ⊗[ℤ] 𝓞 F) M], Module.Finite Λ M → Module.Free Λ M → ∀ (N : Type 1) [AddCommGroup N] [Module (k ⊗[ℤ] 𝓞 F) N] (f : M →ₛₗ[(Algebra.TensorProduct.map π.toIntAlgHom (AlgHom.id ℤ (𝓞 F))).toRingHom] N), Function.Surjective f → (∀ m, f m = 0 → m ∈ (RingHom.ker π) • (⊤ : Submodule Λ M)) → Module.Projective (k ⊗[ℤ] 𝓞 F) N := by sorry
