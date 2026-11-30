-- Prove2me | solution 2 for GlobalTheory.TorsionForm.OneVec.CurvPull.addNat_ne_castAdd
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T13:49:57.915272+00:00
-- url     : https://prove2.me/submissions/32b5dfdc-6817-436d-b6fa-5a9c9bd68e26

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Set

set_option autoImplicit false

theorem solution {n : ℕ} (i k : Fin n) : k.addNat n ≠ Fin.castAdd n i := by
  intro h
  have hv := congrArg Fin.val h
  change k.val + n = i.val at hv
  have hi := i.isLt
  omega
