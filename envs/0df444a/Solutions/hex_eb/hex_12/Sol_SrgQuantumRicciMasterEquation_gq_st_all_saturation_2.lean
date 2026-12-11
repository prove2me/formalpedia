-- Prove2me | solution 2 for SrgQuantumRicciMasterEquation.gq_st_all_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:57:27.831952+00:00
-- url     : https://prove2.me/submissions/7e577400-4821-4a23-bcbe-7c9a1d6e02c7

import Theorems.hex_68.hex_9f.Thm_SrgQuantumRicciMasterEquation_mul_ge_mul_of_ge

open SrgQuantumRicciMasterEquation

theorem solution (s t : Int) (hs : s ≥ 1) (ht : t ≥ 1) :
    let v := (s + 1) * (s * t + 1)
    let k := s * (t + 1)
    let lam := s - 1
    let mu := t + 1
    -- At x = lam: 4*mu*(f(lam) - lam/4) = 2*k*mu - 4*k + 4*mu = 2*s*(t+1)*(t-1) + 4*(t+1)
    (2 * k * mu - 4 * k + 4 * mu) * v > 4 * mu ∧
    -- At x = -1: f(-1) >= f(lam) since (-1)(-1 - lam) = 1 + lam = s > 0!
    4 * ((-1) * (-1) - lam * (-1)) > 0 := by
  dsimp only
  have hv_ge : (s + 1) * (s * t + 1) ≥ 2 * 2 :=
    mul_ge_mul_of_ge (by omega : s + 1 ≥ 2)
      (by have := mul_ge_mul_of_ge hs ht (by omega) (by omega); omega : s * t + 1 ≥ 2)
      (by omega) (by omega)
  have hst : 2 * s * (t + 1) * (t - 1) ≥ 0 := by
    have h1 : 2 * s * (t + 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    exact Int.mul_nonneg h1 (by omega)
  have heq : 2 * (s * (t + 1)) * (t + 1) - 4 * (s * (t + 1)) + 4 * (t + 1)
      = 2 * s * (t + 1) * (t - 1) + 4 * (t + 1) := by grind
  have hge : 2 * (s * (t + 1)) * (t + 1) - 4 * (s * (t + 1)) + 4 * (t + 1) ≥ 4 * (t + 1) := by omega
  have hmul : (2 * (s * (t + 1)) * (t + 1) - 4 * (s * (t + 1)) + 4 * (t + 1)) * ((s + 1) * (s * t + 1))
      ≥ (4 * (t + 1)) * 4 :=
    mul_ge_mul_of_ge hge hv_ge (by omega) (by omega)
  exact ⟨by omega, by omega⟩
