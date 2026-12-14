-- Prove2me | solution 1 for EVSubsidy.Marginal.gamma_derivative
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:52.298407+00:00
-- url     : https://prove2.me/submissions/2e41fef6-1067-4f72-a712-9ea4843d58c0

import Mathlib
import Definitions.hex_0a.hex_16.Def_EVSubsidy_Marginal_Model

open EVSubsidy.Marginal

theorem solution (P : Params) (ω : Policy) (i : Loc)
    (hP : P.Standing) (hω : Regime P ω)
    (hz : ∀ j : Loc, 0 < zStar P ω (xiStar P ω) j) :
    HasDerivAt
      (fun g => lam P {ω with γ := g} (xiStar P ω) i)
      (P.a * lam P ω (xiStar P ω) i) ω.γ := by
  have htail (j : Loc) :
      HasDerivAt (fun g => 1 - H P (zStar P {ω with γ := g} (xiStar P ω) j))
        (P.a * (1 - H P (zStar P ω (xiStar P ω) j))) ω.γ := by
    let z := fun g => zStar P {ω with γ := g} (xiStar P ω) j
    have h0 : 0 < z ω.γ := hz j
    have hd : HasDerivAt z (-1) ω.γ :=
      ((hasDerivAt_id' ω.γ).const_sub P.p).add_const (ue P (xiStar P ω) j / P.T)
    have he : HasDerivAt (fun g => Real.exp (-(P.a * z g)))
        (P.a * (1 - H P (z ω.γ))) ω.γ := by
      simpa [H, h0.not_ge, mul_comm] using (hd.const_mul P.a).neg.exp
    refine he.congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.eventually_mem (Ioi_mem_nhds h0)] with g hg
    change 1 - H P (z g) = Real.exp (-(P.a * z g))
    simp [H, not_le.mpr (show 0 < z g from hg)]
  have hb := (htail .B).const_mul ((1 - P.η) / P.T * phi P (xiStar P ω) i)
  cases i with
  | A =>
    simpa only [lam, mul_add, mul_left_comm] using hb.fun_add ((htail .A).const_mul (P.η / P.T))
  | B =>
    simpa only [lam, mul_left_comm] using hb
