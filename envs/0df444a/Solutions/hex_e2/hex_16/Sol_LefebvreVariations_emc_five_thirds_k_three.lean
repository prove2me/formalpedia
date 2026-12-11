-- Prove2me | solution 1 for LefebvreVariations.emc_five_thirds_k_three
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:40:44.310019+00:00
-- url     : https://prove2.me/submissions/dd74884c-8426-43bb-8ba8-531b67d58955

import Mathlib
import Definitions.hex_89.hex_78.Def_FranklKupavskii2022_EMC_emcMax
import Theorems.hex_38.hex_8d.Thm_FranklKupavskii2022_EMC_erdos_matching_conjecture_five_thirds

set_option autoImplicit false

open FranklKupavskii2022.EMC

theorem solution :
    ∃ s₀ : ℕ, ∀ n s : ℕ, s₀ ≤ s →
      (5 / 3 : ℝ) * s * 3 - (2 / 3) * s ≤ n →
      emcMax n 3 s = n.choose 3 - (n - s).choose 3 := by
  obtain ⟨s₀, h⟩ := FranklKupavskii2022.EMC.erdos_matching_conjecture_five_thirds
  refine ⟨s₀, fun n s hs hn => h n 3 s (by norm_num) hs ?_⟩
  push_cast
  exact hn
