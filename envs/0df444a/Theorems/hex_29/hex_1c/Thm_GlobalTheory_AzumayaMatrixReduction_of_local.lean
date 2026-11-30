-- Prove2me | Theorems.hex_29.hex_1c.Thm_GlobalTheory_AzumayaMatrixReduction_of_local
-- name    : GlobalTheory.AzumayaMatrixReduction.of_local
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:57:42.581103+00:00
-- url     : https://prove2.me/theorems/291cae63-eb7a-43f0-af83-3e2f01356719
-- title:
--   Azumaya Matrix Reduction: of local
-- statement:
--   The Azumaya Matrix Reduction construction uses the of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaMatrixOfFinitePadicAlgebraOfLocal.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaMatrixOfFinitePadicAlgebraOfLocal.lean#L10-L26

import Mathlib
import Definitions.hex_c3.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaBaseChangeStatement
import Definitions.hex_f7.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLocalRingQuotientPairwiseIsCoprimeIInfEqStatement
import Definitions.hex_23.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgEquivMatrixGlueCrtStatement
import Definitions.hex_1e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaMatrixOfFinitePadicAlgebraOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Function
open GlobalTheory GlobalTheory.AzumayaMatrixReduction

theorem GlobalTheory.AzumayaMatrixReduction.of_local : (∀ (ℓ : ℕ) [Fact ℓ.Prime] (A : Type) [CommRing A] [IsLocalRing A] [Algebra ℤ_[ℓ] A]
    [Module.Finite ℤ_[ℓ] A] (Λ : Type) [Ring Λ] [Algebra A Λ] [IsAzumaya A Λ] [Module.Free A Λ]
    (n : ℕ), Module.finrank A Λ = n ^ 2 → Nonempty (Λ ≃ₐ[A] Matrix (Fin n) (Fin n) A)) →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (A : Type) [CommRing A] [Algebra ℤ_[ℓ] A]
    [Module.Finite ℤ_[ℓ] A] (Λ : Type) [Ring Λ] [Algebra A Λ] [IsAzumaya A Λ] [Module.Free A Λ]
    (n : ℕ), Module.finrank A Λ = n ^ 2 → Nonempty (Λ ≃ₐ[A] Matrix (Fin n) (Fin n) A) := by sorry
