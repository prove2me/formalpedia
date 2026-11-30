-- Prove2me | Theorems.hex_05.hex_34.Thm_UpperTheory_Cb_Kun_phi_boxes
-- name    : UpperTheory.Cb.Kun.phi_boxes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:07.769508+00:00
-- url     : https://prove2.me/theorems/0534c8c2-be74-5f4c-b8b3-a67fe3154adc
-- title:
--   Kun: phi boxes
-- statement:
--   The Kun construction uses the phi boxes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BicechCohomologyKunnethDecomposition.lean#L544-L563
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BicechCohomologyKunnethDecomposition.lean#L544-L563

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD
open scoped TensorProduct
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Kun
variable {k : Type} [Field k] {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
  {E E' E'' : Type} [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E'] [AddCommGroup E''] [Module k E'']

theorem UpperTheory.Cb.Kun.phi_boxes [Fintype ι] [Fintype κ] (μ : E →ₗ[k] E' →ₗ[k] E'') (A : Finset ι → Submodule k E)
    (B : Finset κ → Submodule k E') (hA : ∀ s t, s.Nonempty → s ⊆ t → A s ≤ A t)
    (hB : ∀ s t, s.Nonempty → s ⊆ t → B s ≤ B t) (n : ℤ) (u : coch A ⊗[k] coch B)
    (hu : u ∈ Zn (grC A hA) (grC B hB) (n + 2)) : phi μ A B u ∈ Submodule.span k (boxes μ A B n) := by sorry
