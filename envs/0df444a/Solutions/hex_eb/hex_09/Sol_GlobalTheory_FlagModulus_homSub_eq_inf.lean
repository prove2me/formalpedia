-- Prove2me | solution 1 for GlobalTheory.FlagModulus.homSub_eq_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:01:45.277133+00:00
-- url     : https://prove2.me/submissions/aaa60e1d-1d72-431f-b449-838b7140c361

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_7f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetConjOnMatricesKillingIntoSubspaceStatement
import Definitions.hex_b4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagNilradicalFinrankAndAbsDetConj
import Theorems.hex_26.hex_87.Thm_GlobalTheory_FlagModulus_mem_homSub
import Theorems.hex_d2.hex_3f.Thm_GlobalTheory_FlagModulus_mem_killing
import Theorems.hex_e7.hex_cb.Thm_GlobalTheory_FlagModulus_homSub_le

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
    homSub (F (k + 1)) (F k) = killing N (F (k + 1)) ⊓ homSub (F k) (F k) := by
  have hkk : F k ≤ F (k + 1) := hF (Nat.le_succ k)
  ext X
  rw [Submodule.mem_inf, mem_killing, mem_homSub, mem_homSub]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : X ∈ homSub (F k) (F k) := by
      rw [mem_homSub]
      exact ⟨fun y hy => h1 y (hkk hy), h2⟩
    exact ⟨⟨homSub_le hF hN k h3, h1⟩, fun y hy => h1 y (hkk hy), h2⟩
  · rintro ⟨⟨_, h1⟩, _, h2⟩
    exact ⟨h1, h2⟩
end GlobalTheory.FlagModulus
