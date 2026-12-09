-- Prove2me | solution 1 for IntRootFindingCore.graeffe_root_squaring
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:53:54.128891+00:00
-- url     : https://prove2.me/submissions/64823d32-ec4c-4d96-a32a-52c005dc3402

import Definitions.hex_96.hex_ad.Def_IntRootFindingCore_9PVRQA
import Theorems.hex_29.hex_5f.Thm_IntRootFindingCore_evalPoly_even_odd

open IntRootFindingCore

theorem solution (p : List Int) (x : Int) :
    let E := evalPoly (polyEven p) (x * x)
    let O := evalPoly (polyOdd p) (x * x)
    evalPoly p x * evalPoly p (-x) = E * E - (x * x) * (O * O) := by
  dsimp only
  have hpos := evalPoly_even_odd p x
  have hneg := evalPoly_even_odd p (-x)
  have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
  rw [hsq, Int.neg_mul] at hneg
  rw [hpos, hneg]
  let E := evalPoly (polyEven p) (x * x)
  let O := evalPoly (polyOdd p) (x * x)
  change (E + x * O) * (E + -(x * O)) = E * E - (x * x) * (O * O)
  have h1 : (E + x * O) * (E + -(x * O)) = E * E - (x * O) * (x * O) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.mul_neg]
    have hc : (x * O) * E = E * (x * O) := Int.mul_comm _ _
    rw [hc]; omega
  have h2 : (x * O) * (x * O) = (x * x) * (O * O) := by
    calc (x * O) * (x * O)
        = x * (O * (x * O)) := Int.mul_assoc _ _ _
      _ = x * ((x * O) * O) := by rw [Int.mul_comm O (x * O)]
      _ = x * (x * (O * O)) := by rw [Int.mul_assoc]
      _ = (x * x) * (O * O) := (Int.mul_assoc _ _ _).symm
  rw [h1, h2]
