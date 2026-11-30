-- Prove2me | solution 1 for GlobalTheory.FlagModulus.homSub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:47:05.274173+00:00
-- url     : https://prove2.me/submissions/1d869d59-428c-42c1-bcbc-67f5ed9aaf3c

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_7f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetConjOnMatricesKillingIntoSubspaceStatement
import Definitions.hex_b4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagNilradicalFinrankAndAbsDetConj
import Theorems.hex_26.hex_87.Thm_GlobalTheory_FlagModulus_mem_homSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagModulus
variable {n : ℕ}
variable {r : ℕ} {F : ℕ → Submodule ℂ (Fin n → ℂ)} {N : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
namespace GlobalTheory.FlagModulus
theorem _root_.solution (hF : Monotone F)
    (hN : ∀ X, X ∈ N ↔ ∀ s, s < r → ∀ y ∈ F (s + 1), X *ᵥ y ∈ F s) (k : ℕ) :
    homSub (F k) (F k) ≤ N := by
  intro X hX
  rw [mem_homSub] at hX
  rw [hN]
  intro s hs y hy
  rcases Nat.lt_or_ge s k with h | h
  · rw [hX.1 y (hF (Nat.succ_le_of_lt h) hy)]
    exact (F s).zero_mem
  · exact hF h (hX.2 y)
end GlobalTheory.FlagModulus
