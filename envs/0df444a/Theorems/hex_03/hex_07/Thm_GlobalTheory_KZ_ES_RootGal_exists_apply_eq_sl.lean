-- Prove2me | Theorems.hex_03.hex_07.Thm_GlobalTheory_KZ_ES_RootGal_exists_apply_eq_sl
-- name    : GlobalTheory.KZ.ES.RootGal.exists_apply_eq_sl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:45:22.481074+00:00
-- url     : https://prove2.me/theorems/030723b0-a485-5b47-b006-c5197a341566
-- title:
--   Root Gal: exists apply eq sl
-- statement:
--   The Root Gal construction uses the exists apply eq sl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootFFiniteGaloisIsPGroup.lean#L271-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootFFiniteGaloisIsPGroup.lean#L271-L302

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.ES.RootGal.exists_apply_eq_sl (X : Tower Ω ε) (M₀ M m : ℕ) (hM : 0 < M) (hd : M₀ ∣ M) (U : X.K)
    (τ : rootF X M₀ M m U ≃ₐ[levF X M₀] rootF X M₀ M m U) :
    ∃ γ ∈ CongruenceSubgroup.Gamma M₀, ∀ (j : ℕ) (f : X.K) (hf : Lev X M f),
      ((τ ^ j) ⟨_, algebraMap_mem_rootF X M₀ M m U hf⟩ : AlgebraicClosure X.K) =
        algebraMap X.K (AlgebraicClosure X.K) (X.sl (ofSL (γ ^ j)) f) := by sorry
