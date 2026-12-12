-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.Mu.swp_lt
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T22:48:42.6117+00:00
-- url     : https://prove2.me/submissions/f09aaec3-9e2a-4fb3-a5e3-badfed5d0791

import Definitions.hex_16.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MuConc

set_option autoImplicit false

open Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.Mu (swp swp_val)

theorem solution {n : ℕ} (h : Even n) (i : Fin n) :
    (swp n i).val < n / 2 ↔ ¬ i.val < n / 2 := by
  obtain ⟨k, hk⟩ := h
  have hi := i.isLt
  rw [swp_val]
  split_ifs <;> omega
