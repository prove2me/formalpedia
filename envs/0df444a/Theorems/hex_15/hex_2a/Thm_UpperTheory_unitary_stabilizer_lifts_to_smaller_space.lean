-- Prove2me | Theorems.hex_15.hex_2a.Thm_UpperTheory_unitary_stabilizer_lifts_to_smaller_space
-- name    : UpperTheory.unitary_stabilizer_lifts_to_smaller_space
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:07:37.742483+00:00
-- url     : https://prove2.me/theorems/152ae5f8-5b4a-5940-b354-c88f9ee466c8
-- title:
--   Upper Theory: unitary stabilizer lifts to smaller space
-- statement:
--   The Upper Theory construction uses the unitary stabilizer lifts to smaller space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnitaryStabilizerLiftsToSmallerSpace.lean#L213-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnitaryStabilizerLiftsToSmallerSpace.lean#L213-L278

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicArithmetic_DivisorFrames_UnitaryStabilizerLiftsToSmallerSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeBumpB
open scoped GlobalTheory.VacAny

theorem UpperTheory.unitary_stabilizer_lifts_to_smaller_space :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ r s i₀ i₁ : ℕ) (X : Spc F E n) (X₁ : Spc F E n₁) (H : Plane E n n₁),
        B.IsGood σ → X.IsHerm σ B r s → H.IsAdapted σ B X X₁ i₀ i₁ → ∀ (v : Pl F), ∀ k ∈ UAt σ X (evFin F v), ∀ t : (AE F E)ˣ,
          mat k *ᵥ incV F H.x = (t : AE F E) • incV F H.x →
          ∃ g₀ ∈ UAt σ X₁ (evFin F v), ∃ m : UA σ X.J, ∃ u ∈ unip σ X H, IsLevi (W₁ := X₁) H t g₀ m ∧ k = u * m := by sorry
