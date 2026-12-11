-- Prove2me | solution 2 for Airr_8SKAEV.stickelberger_weight_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:52:31.13692+00:00
-- url     : https://prove2.me/submissions/698bdedf-9833-4c76-a2ca-d2822ae7a53d

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (p : Nat) (hp : p ≥ 3) (hodd : p % 2 = 1) :
    let a := (p + 1) / 2
    let b := (p - 1) / 2
    a + b = p ∧ a * a - b * b = p := by
  intro a b
  have hadd : a + b = p := by omega
  have hdiff : a - b = 1 := by omega
  have hba : b ≤ a := by omega
  have hsq : a * a - b * b = (a - b) * (a + b) := by
    have h1 : a * a = (a - b) * a + b * a := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hba]
    have h2 : b * a = b * (a - b) + b * b := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hba]
    have h3 : (a - b) * a + b * (a - b) = (a - b) * (a + b) := by
      rw [Nat.mul_comm b (a - b), ← Nat.mul_add]
    omega
  have hres : a * a - b * b = p := by
    rw [hsq, hdiff, hadd, Nat.one_mul]
  exact ⟨hadd, hres⟩
