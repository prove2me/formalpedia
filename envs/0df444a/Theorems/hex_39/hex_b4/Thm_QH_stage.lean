-- Prove2me | Theorems.hex_39.hex_b4.Thm_QH_stage
-- name    : QH.stage
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:59:24.281293+00:00
-- url     : https://prove2.me/theorems/39b4e436-b1b3-5b8a-8d1c-8d1d7163db97
-- title:
--   QH: stage
-- statement:
--   The QH construction uses the stage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/MeanSquareBounds/StagePow.lean#L41-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/MeanSquareBounds/StagePow.lean#L41-L170

import Definitions.hex_ed.hex_e9.Def_Development_AutomorphicArithmetic_MeanSquareBounds_PrimeSetTwoBounds
import Definitions.hex_92.hex_59.Def_Development_AutomorphicArithmetic_MeanSquareBounds_meanSqK
import Definitions.hex_9b.hex_4f.Def_Development_AutomorphicArithmetic_MeanSquareBounds_BadShare
import Definitions.hex_cd.hex_2d.Def_Development_AutomorphicArithmetic_MeanSquareBounds_BoxOfS
import Definitions.hex_a2.hex_6e.Def_Development_AutomorphicArithmetic_MeanSquareBounds_TwistPrim
import Definitions.hex_3e.hex_d9.Def_Development_AutomorphicArithmetic_MeanSquareBounds_IndUnique
import Definitions.hex_16.hex_59.Def_Development_AutomorphicArithmetic_MeanSquareBounds_CountBad
import Definitions.hex_86.hex_b4.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqCount
import Definitions.hex_87.hex_d7.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTFinal
import Definitions.hex_37.hex_65.Def_Formalism_LandauZeroFreeBounds_SiegelWalfiszAPOfSiegelLower
import Definitions.hex_2a.hex_42.Def_Development_AutomorphicArithmetic_MeanSquareBounds_StagePow
import Theorems.hex_8d.hex_2c.Thm_QH_meanSqK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.HermitianLattices.ZeroFreeRegionGL2 Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
open QH

theorem QH.stage :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε τ K η : ℝ) (R : ℕ), 0 < ε → ε ≤ 1 / 4 → 0 < τ → 1 ≤ K → 0 < η → ∃ Y₀ : ℝ, ∀ Y ≥ Y₀,
      ∀ (U F : ℝ) (m₀ a₀ : ℕ) (Ξ : Finset (Σ N : ℕ, DirichletCharacter ℂ (N + 1))), admitted ε Y U m₀ a₀ → (∀ p : ℕ, p.Prime → p ∣ m₀ → (p : ℝ) ≤ Y ^ (ε / 5) ∨ (Y ^ K) ^ 400 < (p : ℝ)) →
      1 ≤ F → F ≤ U ^ (1 / 2 : ℝ) → Ξ.card ≤ R → (∀ ξ ∈ Ξ, ξ.2.IsPrimitive ∧ ((ξ.1 + 1 : ℕ) : ℝ) ≤ F) →
      (PPset m₀ a₀ U).Nonempty ∧ ∀ B ⊆ PPset m₀ a₀ U,
        (∀ q ∈ B, ∃ ξ ∈ Ξ, ∃ M : ℕ, M ≠ 0 ∧ ¬ BoxAll (F * U) C τ Y (Y ^ K) (fun n => ξ.2 n * J q n) M) →
        (B.card : ℝ) ≤ η * (PPset m₀ a₀ U).card := by sorry
