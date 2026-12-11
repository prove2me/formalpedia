-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.cartier_universal_laws
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:56:50.070259+00:00
-- url     : https://prove2.me/submissions/85eb283e-498a-4053-99f7-4b3a3983c055

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {R : Type} {p : Nat} (F : PerfectCharP R p) :
    (∀ (f : LaurentForm R) (m : Int), cartierOp F (extDeriv F f) m = F.ring.zero) ∧
    (∀ (ω : LaurentForm R), res0 (cartierOp F ω) = F.frobInv (res0 ω)) ∧
    (∀ (a : R) (r : Int) (ω : LaurentForm R) (m : Int),
      cartierOp F (fun k => F.ring.mul (F.frob a) (ω (k - (p : Int) * r))) (m + r)
      = F.ring.mul a (cartierOp F ω m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f m
    simp only [cartierOp, extDeriv]
    have : (p : Int) * m + ((p : Int) - 1) + 1 = (p : Int) * (m + 1) := by rw [Int.mul_add, Int.mul_one]; omega
    rw [this, F.zmul_mul_p, F.frobInv_zero]
  · intro ω
    simp only [res0, cartierOp]
    have h : (p : Int) * (-1) + ((p : Int) - 1) = -1 := by omega
    rw [h]
  · intro a r ω m
    simp only [cartierOp]
    rw [F.frobInv_mul, F.frobInv_frob]
    have h : (p : Int) * (m + r) + ((p : Int) - 1) - (p : Int) * r = (p : Int) * m + ((p : Int) - 1) := by
      rw [Int.mul_add]; omega
    rw [h]
