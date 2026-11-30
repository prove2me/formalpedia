-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.exists_ratio_chart_derivations_from_delta_frame
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T09:51:45.970152+00:00
-- url     : https://prove2.me/submissions/3d5e391d-569e-4de0-82c9-dd268e511179

import Definitions.hex_76.hex_da.Def_HodgeComputerFourPlusTwoRatioChartFrame
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section

open HodgeComputer.FourPlusTwoResidual

/-- Inverse of the ratio-chart δ-frame: the unique linear change-of-derivation
`D_r = a·δ₁`, `D_s = (a t)·δ₃`, `D_t = a·δ₂ + (a s)·δ₃`. -/
theorem solution
    {K : Type} [Field K] [CharZero K]
    (δ : Fin 4 → Derivation ℤ K K)
    (a s t : K)
    (ha : a ≠ 0) (ht : t ≠ 0) :
    ∃ (Dr Ds Dt : Derivation ℤ K K),
      RatioChartDeltaFrame δ Dr Ds Dt a s t := by
  let Dr : Derivation ℤ K K := a • δ 1
  let Ds : Derivation ℤ K K := (a * t) • δ 3
  let Dt : Derivation ℤ K K := a • δ 2 + (a * s) • δ 3
  refine ⟨Dr, Ds, Dt, ha, ht, ?h1, ?h2, ?h3⟩
  · intro z
    change δ 1 z = (a • δ 1) z / a
    rw [Derivation.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ ha]
  · intro z
    change δ 2 z = ((a • δ 2 + (a * s) • δ 3) z - s / t * ((a * t) • δ 3) z) / a
    have hat : a * t ≠ 0 := mul_ne_zero ha ht
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    field_simp [ha, ht, hat]
    ring
  · intro z
    change δ 3 z = ((a * t) • δ 3) z / (a * t)
    have hat : a * t ≠ 0 := mul_ne_zero ha ht
    rw [Derivation.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hat]
