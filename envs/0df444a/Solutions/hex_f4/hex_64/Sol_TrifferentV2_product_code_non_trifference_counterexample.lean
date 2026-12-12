-- Prove2me | solution 1 for TrifferentV2.product_code_non_trifference_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:35:36.918881+00:00
-- url     : https://prove2.me/submissions/9ab25897-86f1-4478-a198-9792d735c8c5

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX
import Theorems.hex_fe.hex_6a.Thm_TrifferentV2_exact_small_blocklength_trifferent_bounds

open TrifferentV2 TrifferentV2.F9

theorem solution :
    IsTrifferentCode 1 triffCode1 ∧
    ¬ IsTrifferentCode 2 prodCode1x1 ∧
    ([0, 0] ∈ prodCode1x1 ∧ [0, 1] ∈ prodCode1x1 ∧ [1, 0] ∈ prodCode1x1 ∧
      trifferentAt [0, 0] [0, 1] [1, 0] = false) := by
  refine ⟨exact_small_blocklength_trifferent_bounds.1.1, ?_, by decide⟩
  intro htr
  have h := htr.2.2 [0, 0] (by decide) [0, 1] (by decide) [1, 0] (by decide)
    (by decide) (by decide) (by decide)
  have hf : trifferentAt [0, 0] [0, 1] [1, 0] = false := rfl
  rw [hf] at h
  contradiction
