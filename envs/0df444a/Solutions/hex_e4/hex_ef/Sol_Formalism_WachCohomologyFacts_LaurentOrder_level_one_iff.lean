-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.level_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:29:50.65642+00:00
-- url     : https://prove2.me/submissions/fcfab264-b2bd-415e-8918-7215498d9849

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WachCohomologyFacts.TopB
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.LaurentOrder
variable {k : Type} [Field k]
variable {ℓ : ℕ} (P : PsiData k ℓ)
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution (hℓ : 1 ≤ ℓ) {b m c : ℤ} (hb : b = ℓ * m + c) (h1 : 2 - (ℓ : ℤ) ≤ c) (h2 : c ≤ 1) :
    c = 1 ↔ (ℓ : ℤ) ∣ b - 1 := by
  constructor
  · intro h; subst h; exact ⟨m, by rw [hb]; ring⟩
  · intro h
    have hd : (ℓ : ℤ) ∣ c - 1 := by
      have : c - 1 = (b - 1) - ℓ * m := by rw [hb]; ring
      rw [this]; exact dvd_sub h (dvd_mul_right _ _)
    obtain ⟨t, ht⟩ := hd
    have hpos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
    rcases lt_trichotomy t 0 with ht0 | ht0 | ht0
    · have : (ℓ : ℤ) * t ≤ -ℓ := by nlinarith
      linarith
    · subst ht0; linarith
    · have : (ℓ : ℤ) * t ≥ ℓ := by nlinarith
      linarith
end Formalism.WachCohomologyFacts.LaurentOrder
