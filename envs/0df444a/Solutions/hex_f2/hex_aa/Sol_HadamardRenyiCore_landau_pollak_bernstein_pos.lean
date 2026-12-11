-- Prove2me | solution 1 for HadamardRenyiCore.landau_pollak_bernstein_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:27:10.753073+00:00
-- url     : https://prove2.me/submissions/ad820117-e117-464e-a892-5434a050961e

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (s k d : Int) (hs : 1 ≤ s) (hk0 : 0 ≤ k) (hkd : k ≤ d) :
    0 < bernB0 s ∧ 0 < bernB1 s ∧ 0 < bernB2 s ∧ 0 < bernB3 s ∧
    0 ≤ bernB0 s * ((d - k) * (d - k) * (d - k))
      + 3 * bernB1 s * (k * (d - k) * (d - k))
      + 3 * bernB2 s * (k * k * (d - k))
      + bernB3 s * (k * k * k) := by
  have hs2 : 1 ≤ s * s := by nlinarith
  have hs3 : 1 ≤ s * s * s := by nlinarith
  have h0 : 0 < bernB0 s := by unfold bernB0; nlinarith
  have h1 : 0 < bernB1 s := by unfold bernB1; nlinarith
  have h2 : 0 < bernB2 s := by unfold bernB2; nlinarith
  have h3 : 0 < bernB3 s := by unfold bernB3; nlinarith
  have hv : 0 ≤ d - k := by omega
  refine ⟨h0, h1, h2, h3, ?_⟩
  have := mul_nonneg (mul_nonneg hv hv) hv
  have e1 := mul_nonneg (mul_nonneg hk0 hv) hv
  have e2 := mul_nonneg (mul_nonneg hk0 hk0) hv
  have e3 := mul_nonneg (mul_nonneg hk0 hk0) hk0
  have := mul_nonneg h0.le this
  have := mul_nonneg h1.le e1
  have := mul_nonneg h2.le e2
  have := mul_nonneg h3.le e3
  nlinarith
