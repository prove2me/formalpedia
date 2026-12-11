-- Prove2me | solution 1 for RechtReSharp.cheb_double_coupled
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:40:35.114842+00:00
-- url     : https://prove2.me/submissions/f92a4215-4427-42bf-a37e-cd8fdaaee331

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD
import Theorems.hex_e5.hex_a8.Thm_RechtReSharp_cheb_cassini

open RechtReSharp

theorem solution (r : Nat) (x : Int) :
    chebT (2 * r) x = 2 * chebT r x * chebT r x - 1 ∧
    chebT (2 * r + 1) x = 2 * chebT (r + 1) x * chebT r x - x := by
  induction r with
  | zero =>
    simp [chebT]; omega
  | succ k ih =>
    have ⟨h0, h1⟩ := ih
    have h2k2 : chebT (2 * (k + 1)) x = 2 * x * chebT (2 * k + 1) x - chebT (2 * k) x := by
      have : 2 * (k + 1) = (2 * k) + 2 := by omega
      rw [this]; rfl
    have h2k3 : chebT (2 * (k + 1) + 1) x = 2 * x * chebT (2 * (k + 1)) x - chebT (2 * k + 1) x := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this]; rfl
    have hTk2 : chebT (k + 2) x = 2 * x * chebT (k + 1) x - chebT k x := rfl
    have hCas := cheb_cassini k x
    have hStep1 : chebT (2 * (k + 1)) x = 2 * chebT (k + 1) x * chebT (k + 1) x - 1 := by
      grind
    constructor
    · exact hStep1
    · grind
