-- Prove2me | solution 1 for Airr_994VCY.OV100.centered3_p4_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:29:16.97817+00:00
-- url     : https://prove2.me/submissions/d1b40c63-695f-49ff-ba19-48ddf5c880a5

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (z1 z2 z3 : Int) (hsum : z1 + z2 + z3 = 0) :
    2 * (z1 * z1 * z1 * z1 + z2 * z2 * z2 * z2 + z3 * z3 * z3 * z3) =
    (z1 * z1 + z2 * z2 + z3 * z3) * (z1 * z1 + z2 * z2 + z3 * z3) := by
  have hz : z3 = -z1 - z2 := by omega
  subst hz
  have h1 : ∀ x : Int, z2 * (z1 * x) = z1 * (z2 * x) := fun x => Int.mul_left_comm z2 z1 x
  have h2 : z2 * z1 = z1 * z2 := Int.mul_comm z2 z1
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
    Int.mul_assoc, h1, h2]
  omega
