-- Prove2me | solution 2 for SZ.mem_S_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:13.716861+00:00
-- url     : https://prove2.me/submissions/1d8ce2fa-cab8-4d04-a19c-8f0d419b24db

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Definitions.hex_87.hex_e1.Def_SZ_Defs
set_option autoImplicit false
open SZ
open Int
theorem solution {α : ℝ} : α ∈ S ↔ 1 < α ∧ α ∉ MahlerZ := by 
  exact Iff.rfl
