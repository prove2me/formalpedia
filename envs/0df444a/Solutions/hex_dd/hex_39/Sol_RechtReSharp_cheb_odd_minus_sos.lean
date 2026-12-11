-- Prove2me | solution 1 for RechtReSharp.cheb_odd_minus_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:41:59.728835+00:00
-- url     : https://prove2.me/submissions/926c20e8-f39d-4070-8d7b-ee6594939a11

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD
import Theorems.hex_87.hex_e7.Thm_RechtReSharp_cheb_VW_pair
import Theorems.hex_e5.hex_a8.Thm_RechtReSharp_cheb_cassini
import Theorems.hex_ff.hex_a1.Thm_RechtReSharp_cheb_double_coupled

open RechtReSharp

theorem solution (r : Nat) (x : Int) :
    1 - chebT (2 * r + 1) x = (1 - x) * chebW r x * chebW r x := by
  by_cases hx : x = 1
  · subst hx
    have hTone : forall m : Nat, chebT (m + 1) 1 = 1 ∧ chebT m 1 = 1 := by
      intro m; induction m with
      | zero => simp [chebT]
      | succ j ihj =>
        have hrec : chebT (j + 1 + 1) 1 = 2 * 1 * chebT (j + 1) 1 - chebT j 1 := rfl
        omega
    have h1 := (hTone (2 * r)).1
    omega
  · have hne : 1 - x ≠ 0 := by omega
    have hW := (cheb_VW_pair r x).2.1
    have hCas := cheb_cassini r x
    have hD := (cheb_double_coupled r x).2
    have hmul : (1 - x) * (1 - chebT (2 * r + 1) x) =
        (1 - x) * ((1 - x) * chebW r x * chebW r x) := by grind
    exact Int.eq_of_mul_eq_mul_left hne hmul
