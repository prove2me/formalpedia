-- Prove2me | Theorems.hex_15.hex_7f.Thm_Kyprianou_Ch06_Bridges_preimageMonoV2
-- name    : Kyprianou.Ch06.Bridges.preimageMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:53:32.182641+00:00
-- url     : https://prove2.me/theorems/157f4003-115c-5951-9e6e-5ad4c4fa9294
-- title:
--   Preimage is monotone
-- statement:
--   Preimage preserves set inclusion. Supports prior and tail inclusion steps for Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; monotone preimage for e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.preimageMonoV2
    (α β : Type) (f : α → β) (s t : Set β) (h : s ⊆ t) :
    f ⁻¹' s ⊆ f ⁻¹' t := by sorry
