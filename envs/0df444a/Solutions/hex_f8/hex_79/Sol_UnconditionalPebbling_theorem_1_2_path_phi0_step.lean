-- Prove2me | solution 1 for UnconditionalPebbling.theorem_1_2_path_phi0_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:03:42.66195+00:00
-- url     : https://prove2.me/submissions/538e42dd-ce16-4804-8340-223d5309b55d

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_f3.hex_48.Thm_UnconditionalPebbling_natSum_congr
import Theorems.hex_7b.hex_66.Thm_UnconditionalPebbling_natSum_weighted_step

open UnconditionalPebbling

theorem solution {k : Nat} {c c' : Config}
    (hs : PebStep (pathGraph k) c c') :
    (hs.v + 1 = hs.u ∧ phi0Scaled k c' = phi0Scaled k c) ∨
    (hs.u + 1 = hs.v ∧ phi0Scaled k c' + 3 * 2 ^ (k - 1 - hs.v) = phi0Scaled k c) := by
  have hne : hs.u ≠ hs.v := fun h => (pathGraph k).loopless hs.u (h ▸ hs.hadj)
  have hw := natSum_weighted_step hs.hu hs.hv hne c (fun i => 2 ^ (k - 1 - i)) hs.hge
  have hceq : phi0Scaled k c' =
      natSum k (fun i => 2 ^ (k - 1 - i) * moveCfg c hs.u hs.v i) := by
    unfold phi0Scaled
    apply natSum_congr; intro i hi; rw [hs.heq i hi]
  unfold moveCfg at hceq
  rw [← hceq] at hw
  unfold phi0Scaled at hw ⊢
  rcases hs.hadj with hright | hleft
  · right; refine ⟨hright, ?_⟩
    have hexp : k - 1 - hs.u = (k - 1 - hs.v) + 1 := by have := hs.hv; omega
    rw [hexp, Nat.pow_succ] at hw
    omega
  · left; refine ⟨hleft, ?_⟩
    have hexp : k - 1 - hs.v = (k - 1 - hs.u) + 1 := by have := hs.hu; omega
    rw [hexp, Nat.pow_succ] at hw
    omega
