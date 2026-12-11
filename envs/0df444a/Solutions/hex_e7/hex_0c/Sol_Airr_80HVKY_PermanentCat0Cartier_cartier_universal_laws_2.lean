-- Prove2me | solution 2 for Airr_80HVKY.PermanentCat0Cartier.cartier_universal_laws
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:29:16.497455+00:00
-- url     : https://prove2.me/submissions/759882b1-b7ec-47ff-8aa5-e52cb70cc750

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
    unfold cartierOp extDeriv
    have hidx : (p : Int) * m + ((p : Int) - 1) + 1 = (p : Int) * (m + 1) := by
      rw [Int.mul_add, Int.mul_one]; omega
    rw [hidx, F.zmul_mul_p (m + 1) (f ((p : Int) * (m + 1))), F.frobInv_zero]
  · intro ω
    unfold res0 cartierOp
    have hidx : (p : Int) * (-1) + ((p : Int) - 1) = -1 := by
      rw [Int.mul_neg, Int.mul_one]; omega
    rw [hidx]
  · intro a r ω m
    unfold cartierOp
    have hidx : (p : Int) * (m + r) + ((p : Int) - 1) - (p : Int) * r
              = (p : Int) * m + ((p : Int) - 1) := by
      rw [Int.mul_add]; omega
    dsimp only
    rw [hidx, F.frobInv_mul, F.frobInv_frob]
