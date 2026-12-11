-- Prove2me | solution 1 for SunflowerBehrendV2.IntVec.sqNorm_vsub_expand
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:53:03.920129+00:00
-- url     : https://prove2.me/submissions/2572e442-83d9-434c-a45b-791755f3c26f

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {m : Nat} (x y : IntVec m) :
    sqNorm (vsub x y) = sqNorm x - 2 * dot x y + sqNorm y := by
  induction x with
  | nil => cases y; rfl
  | cons a rest ih =>
      cases y with | cons b rest' =>
      unfold sqNorm at ih ⊢
      simp only [vsub, dot]
      have h1 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
        omega
      have ih' := ih rest'
      omega
