-- Prove2me | solution 1 for MehtaSchwabRG.coupling_condProb
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:07:25.262452+00:00
-- url     : https://prove2.me/submissions/29dfd0d2-08cd-413f-bd6d-e8857c02cc53

import Definitions.hex_10.hex_bf.Def_MehtaSchwabRG_Defs

set_option autoImplicit false
open MehtaSchwabRG Real

variable {V Hid : Type*} [Fintype V] [Nonempty V] [Fintype Hid] [Nonempty Hid]

theorem solution (H : V → ℝ) (E : V → Hid → ℝ) (v : V) (h : Hid) :
    exp (couplingT H E v h) = condProb E v h * exp (H v - hamiltonianRBMVisible E v) := by
  classical
  have hpos : 0 < ∑ h' : Hid, exp (-E v h') :=
    Finset.sum_pos (fun h' _ => Real.exp_pos (-E v h'))
      ⟨h, Finset.mem_univ h⟩
  rw [couplingT, condProb, hamiltonianRBMVisible, sub_neg_eq_add,
    Real.exp_add, Real.exp_add, Real.exp_log hpos]
  field_simp [hpos.ne'] <;> ring
