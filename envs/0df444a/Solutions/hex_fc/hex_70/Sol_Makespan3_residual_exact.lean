-- Prove2me | solution 1 for Makespan3.residual_exact
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T22:50:57.983458+00:00
-- url     : https://prove2.me/submissions/910123f9-52f2-4487-be35-af21c1f6ae46
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_99.hex_d4.Thm_Makespan3_upper
import Theorems.hex_21.hex_29.Thm_Makespan3_four_job_lower
import Theorems.hex_84.hex_59.Thm_Makespan3_history_optimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

open Makespan3

namespace Makespan3.ResidualExactProof

/-- A strict bound can never be below a forced lower bound. -/
theorem forced_le_strict (r : LockRule) (q ρ : ℝ) (hF : ForcedLower r q)
    (hS : StrictBound r ρ) : q ≤ ρ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨n, I, T, hI, hT, ⟨es, hes⟩, hbad⟩ := hF ρ hlt
  obtain ⟨e, he, hfin⟩ := hbad es hes
  have := hS.2 n I hI T hT es hes e he
  linarith

/-- `26038/18019 = 1 + w` with `w = 8019/18019`, and `w < v` because the cubic
`t^3 - t^2 - 2t + 1` is positive at `w`, vanishes at `v`, and decreases on `(0, 1)`. -/
theorem sep (v : ℝ) (hv : RootV v) : 26038/18019 < 1 + v := by
  obtain ⟨hv1, hv2, hv3⟩ := hv
  by_contra hle
  push Not at hle
  have hw : v ≤ 8019/18019 := by linarith
  have hfw : (0:ℝ) < (8019/18019)^3 - (8019/18019)^2 - 2*(8019/18019) + 1 := by norm_num
  -- f(v) - f(w) = (v - w)(v^2 + v w + w^2 - v - w - 2), with a negative second factor
  have hfac : v^3 - v^2 - 2*v + 1 - ((8019/18019)^3 - (8019/18019)^2 - 2*(8019/18019) + 1)
      = (v - 8019/18019) * (v^2 + v*(8019/18019) + (8019/18019)^2 - v - 8019/18019 - 2) := by
    ring
  have hneg : v^2 + v*(8019/18019) + (8019/18019)^2 - v - 8019/18019 - 2 < 0 := by nlinarith
  have hprod : 0 ≤ (v - 8019/18019) * (v^2 + v*(8019/18019) + (8019/18019)^2 - v
      - 8019/18019 - 2) := mul_nonneg_of_nonpos_of_nonpos (by linarith) hneg.le
  linarith

end Makespan3.ResidualExactProof

theorem solution : Makespan3.ResidualExact := by
  have hadm : Admissible (1981/10000) (973/5000) := by
    refine ⟨by norm_num, by norm_num, by norm_num⟩
  have hq : (1:ℝ) + (1 - 1981/10000)/(2 - 1981/10000) = 26038/18019 := by norm_num
  have hF := Makespan3.four_job_lower .residual (1981/10000) (973/5000) hadm
  rw [hq] at hF
  obtain ⟨hv, hvprops⟩ := Makespan3.history_optimal
  refine ⟨⟨Makespan3.upper.2, hF⟩, Makespan3.ResidualExactProof.sep, ?_⟩
  intro A L ρ hAL hS
  obtain ⟨v, hrv, -⟩ := hv
  have h1 : 1 + v ≤ ρ :=
    Makespan3.ResidualExactProof.forced_le_strict _ _ _ ((hvprops v hrv).2.1 A L hAL) hS
  linarith [Makespan3.ResidualExactProof.sep v hrv]
