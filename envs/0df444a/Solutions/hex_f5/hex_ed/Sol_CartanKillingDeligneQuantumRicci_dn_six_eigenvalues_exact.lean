-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.dn_six_eigenvalues_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:28:18.489119+00:00
-- url     : https://prove2.me/submissions/4a131c2b-6d2c-4229-9f4c-16e12a038876

import Mathlib

theorem solution (n : Int) :
    let V := 2 * n * (n - 1)
    let smD := V - 1
    let T0D := (8 * n * n - 33 * n + 32) * V - smD
    let T1D := 2 * (n - 3) * V - smD
    let T2D := -(3 * n - 4) * V - smD
    let T3D := -2 * (n - 2) * (n - 2) * V - smD
    let T4D := 2 * (n - 2) * V - smD
    let T5D := (n - 2) * V - smD
    T0D + T1D + 2 * (n - 3) * T2D + T3D + T4D + 2 * (n - 3) * T5D
      = ((2 * n - 5) * V + 4) * (n - 2) ∧
    T0D + T1D + 2 * (n - 3) * T2D - T3D - T4D - 2 * (n - 3) * T5D
      = (2 * n - 1) * V * (n - 2) ∧
    T0D - T1D + T3D - T4D = (6 * n - 17) * V * (n - 2) ∧
    T0D + T1D - 2 * T2D + T3D + T4D - 2 * T5D = (6 * n - 5) * V * (n - 2) ∧
    T0D - T1D - T3D + T4D = (10 * n - 21) * V * (n - 2) ∧
    T0D + T1D - 2 * T2D - T3D - T4D + 2 * T5D = (10 * n - 13) * V * (n - 2) := by
  intro V smD T0D T1D T2D T3D T4D T5D
  simp only [V, smD, T0D, T1D, T2D, T3D, T4D, T5D]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
