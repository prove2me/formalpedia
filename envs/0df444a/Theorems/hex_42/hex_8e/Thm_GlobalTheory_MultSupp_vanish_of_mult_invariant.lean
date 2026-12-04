-- Prove2me | Theorems.hex_42.hex_8e.Thm_GlobalTheory_MultSupp_vanish_of_mult_invariant
-- name    : GlobalTheory.MultSupp.vanish_of_mult_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:49:09.625518+00:00
-- url     : https://prove2.me/theorems/428e44fa-9791-5f48-84b9-fdd303a0c3fc
-- title:
--   Mult Supp: vanish of mult invariant
-- statement:
--   The Mult Supp construction uses the vanish of mult invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishOfMultInvariant.lean#L12-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishOfMultInvariant.lean#L12-L83

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_99.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatPartitionOfUnity
import Definitions.hex_24.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzB
import Definitions.hex_a9.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishOfMultInvariant
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.SplitFlip
open scoped Matrix
open GlobalTheory GlobalTheory.MultSupp

theorem GlobalTheory.MultSupp.vanish_of_mult_invariant : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a d : ℕ) (ℓ : Fin a → k), ℓ ≠ 0 → ∀ (ψv : AddChar k ℂ), Continuous ψv → ψv ≠ 1 →
    ∀ L : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin d) k) →ₗ⋆[ℂ] ℂ,
      (∀ (z : Fin d → k) (Ψ Ψ' : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin d) k)), Ψ'.1 = (fun Y => ψv (ℓ ⬝ᵥ (Y *ᵥ z)) * Ψ.1 Y) → L Ψ' = L Ψ) →
      ∀ Ψ : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin d) k), (∀ Y : Matrix (Fin a) (Fin d) k, Matrix.vecMul ℓ Y = 0 → Ψ.1 Y = 0) → L Ψ = 0 := by sorry
