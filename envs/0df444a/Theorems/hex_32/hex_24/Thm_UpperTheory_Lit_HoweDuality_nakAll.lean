-- Prove2me | Theorems.hex_32.hex_24.Thm_UpperTheory_Lit_HoweDuality_nakAll
-- name    : UpperTheory.Lit.HoweDuality.nakAll
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:14:06.268258+00:00
-- url     : https://prove2.me/theorems/32248d86-6c4a-40a2-a76a-442cc3106472
-- title:
--   Howe Duality: nak All
-- statement:
--   The Howe Duality construction uses the nak All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/HoweDuality/NakAll.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/HoweDuality/NakAll.lean#L11-L36

import Mathlib
import Definitions.hex_13.hex_16.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_FactorApply
import Definitions.hex_60.hex_2c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_RadFin
import Definitions.hex_26.hex_82.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_Nak
import Definitions.hex_4c.hex_0f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_SlotBasic
import Definitions.hex_fa.hex_00.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_PartStable
import Definitions.hex_ee.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorEqTopOrLeKerFiniteLengthModulesStatement
import Definitions.hex_ee.hex_a6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_NakAll
import Theorems.hex_a3.hex_4c.Thm_GlobalTheory_TensHead_MinStab_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open UpperTheory.Lit.HoweDuality

theorem UpperTheory.Lit.HoweDuality.nakAll :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {M₀ : Type} [AddCommGroup M₀] [Module ℂ M₀] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] (Op : ∀ i, Set (Module.End ℂ (M i))) (Rel K : ∀ i, Submodule ℂ (M i)), (∀ i, Stable (Op i) (Rel i)) → (∀ i, Stable (Op i) (K i)) → (∀ i, Rad (Op i) (Rel i) (K i)) → ∀ N : Submodule ℂ (M₀ ⊗[ℂ] (⨂[ℂ] i, M i)), (∀ i, ∀ x ∈ Rel i, ∀ (x₀ : M₀) (y : ∀ j, M j), x₀ ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ (Function.update y i x) ∈ N) → (∀ i, ∀ g ∈ Op i, ∀ t ∈ N, TensorProduct.map LinearMap.id (PiTensorProduct.map (Function.update (fun j => (LinearMap.id : M j →ₗ[ℂ] M j)) i g)) t ∈ N) → N ⊔ (⨆ i, part M₀ i (K i)) = ⊤ → N = ⊤ := by sorry
