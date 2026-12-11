-- Prove2me | solution 1 for SunflowerBehrendV2.IntVec.dot_vscale_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:52:35.61262+00:00
-- url     : https://prove2.me/submissions/cfe9ba4f-98be-46ee-ac12-dcea429bd8f8

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution (c : Int) {m : Nat} (x y : IntVec m) :
    dot (vscale c x) y = c * dot x y := by
  induction x with
  | nil => cases y; simp [vscale, dot]
  | cons a rest ih =>
      cases y with | cons b rest' =>
      simp only [vscale, dot, ih rest', Int.mul_add, Int.mul_assoc]
