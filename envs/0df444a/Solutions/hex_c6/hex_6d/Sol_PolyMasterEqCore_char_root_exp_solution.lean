-- Prove2me | solution 1 for PolyMasterEqCore.char_root_exp_solution
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:03:36.415503+00:00
-- url     : https://prove2.me/submissions/cade7f87-afff-4bca-b7c7-de9b6ea9e8f2

import Definitions.hex_64.hex_ee.Def_PolyMasterEqCore_9SRBQA
import Theorems.hex_7d.hex_97.Thm_PolyMasterEqCore_ipow_add

open PolyMasterEqCore

theorem solution (p : List Int) (r : Int) (t : Nat) :
    applyPoly p (ipow r) t = ipow r t * evalPoly p r := by
  unfold evalPoly
  have hshift : ∀ (q : List Int) (s : Nat), applyPoly q (ipow r) s = ipow r s * applyPoly q (ipow r) 0 := by
    intro q
    induction q with
    | nil => intro s; unfold applyPoly; exact (Int.mul_zero _).symm
    | cons c qs ih =>
      intro s
      unfold applyPoly
      have h1 := ih (s + 1)
      have h2 := ih 1
      have hpow0 : ipow r 0 = 1 := rfl
      have hpow1 : ipow r 1 = r := by change r * 1 = r; exact Int.mul_one r
      have hps : ipow r (s + 1) = ipow r s * r := by
        rw [ipow_add, hpow1]
      rw [h1, h2, hpow0, Int.mul_one, hpow1, hps, Int.mul_add, Int.mul_assoc]
      have hc : c * ipow r s = ipow r s * c := Int.mul_comm c (ipow r s)
      rw [hc]
  exact hshift p t
