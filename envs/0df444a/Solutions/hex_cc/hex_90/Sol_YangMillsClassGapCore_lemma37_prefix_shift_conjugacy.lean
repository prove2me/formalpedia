-- Prove2me | solution 1 for YangMillsClassGapCore.lemma37_prefix_shift_conjugacy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:31:57.751988+00:00
-- url     : https://prove2.me/submissions/ea847816-3188-4bf2-8a10-6acbfed028be

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S
import Theorems.hex_8a.hex_d7.Thm_YangMillsClassGapCore_conj_inv
import Theorems.hex_24.hex_af.Thm_YangMillsClassGapCore_group_inv_inv
import Theorems.hex_9d.hex_32.Thm_YangMillsClassGapCore_group_inv_mul

open YangMillsClassGapCore

theorem solution {G : Type} (grp : GroupOps G)
    (g h a1 b1 y : G) :
    annularWord grp (conj grp a1 g) (conj grp b1 h)
      (grp.mul (grp.mul (grp.inv a1) y) b1)
    = conj grp a1 (annularWord grp g h y) := by
  unfold annularWord
  rw [conj_inv]
  rw [group_inv_mul, group_inv_mul, group_inv_inv]
  unfold conj
  repeat rw [grp.mul_assoc]
  -- Reduce inner `a1 · a1⁻¹ = 1`
  have ha : grp.mul a1 (grp.mul (grp.inv a1)
      (grp.mul y (grp.mul b1 (grp.mul (grp.inv b1)
      (grp.mul (grp.inv h) (grp.mul b1 (grp.mul (grp.inv b1)
      (grp.mul (grp.inv y) a1))))))))
      = grp.mul y (grp.mul (grp.inv h) (grp.mul (grp.inv y) a1)) := by
    rw [← grp.mul_assoc a1 (grp.inv a1), grp.mul_right_inv, grp.one_mul]
    rw [← grp.mul_assoc b1 (grp.inv b1), grp.mul_right_inv, grp.one_mul]
    rw [← grp.mul_assoc b1 (grp.inv b1), grp.mul_right_inv, grp.one_mul]
  rw [ha]
