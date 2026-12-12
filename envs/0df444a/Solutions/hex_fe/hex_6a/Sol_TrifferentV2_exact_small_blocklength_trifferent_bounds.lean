-- Prove2me | solution 1 for TrifferentV2.exact_small_blocklength_trifferent_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:34:18.164201+00:00
-- url     : https://prove2.me/submissions/87caa6ba-4994-41ce-8663-75a3bae47754

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX
import Theorems.hex_32.hex_c7.Thm_TrifferentV2_tetracode_trifferent_and_constant_distance_three
import Theorems.hex_d1.hex_8a.Thm_TrifferentV2_trifferent_len1_le_3
import Theorems.hex_8e.hex_9f.Thm_TrifferentV2_trifferent_sharpened_exponential_upper_bound

open TrifferentV2 TrifferentV2.F9

theorem solution :
    (IsTrifferentCode 1 triffCode1 ∧ triffCode1.length = 3 ∧
      ∀ C, IsTrifferentCode 1 C → C.length ≤ 3) ∧
    (IsTrifferentCode 2 triffCode2 ∧ triffCode2.length = 4 ∧
      ∀ C, IsTrifferentCode 2 C → C.length ≤ 4) ∧
    (IsTrifferentCode 3 triffCode3 ∧ triffCode3.length = 6 ∧
      ∀ C, IsTrifferentCode 3 C → C.length ≤ 6) ∧
    (IsTrifferentCode 4 tetracode ∧ tetracode.length = 9 ∧
      ∀ C, IsTrifferentCode 4 C → C.length ≤ 9) := by
  have hub := trifferent_sharpened_exponential_upper_bound
  have h1 : IsTrifferentCode 1 triffCode1 := by
    refine ⟨by decide, by decide, ?_⟩
    intro x hx y hy z hz h1 h2 h3
    revert x y z hx hy hz h1 h2 h3
    decide
  have h2 : IsTrifferentCode 2 triffCode2 := by
    refine ⟨by decide, by decide, ?_⟩
    intro x hx y hy z hz h1 h2 h3
    revert x y z hx hy hz h1 h2 h3
    decide
  have h3 : IsTrifferentCode 3 triffCode3 := by
    refine ⟨by decide, by decide, ?_⟩
    intro x hx y hy z hz h1 h2 h3
    revert x y z hx hy hz h1 h2 h3
    decide
  exact ⟨⟨h1, rfl, trifferent_len1_le_3⟩,
         ⟨h2, rfl, hub.1⟩,
         ⟨h3, rfl, hub.2.1⟩,
         ⟨tetracode_trifferent_and_constant_distance_three.1, rfl, hub.2.2.1⟩⟩
