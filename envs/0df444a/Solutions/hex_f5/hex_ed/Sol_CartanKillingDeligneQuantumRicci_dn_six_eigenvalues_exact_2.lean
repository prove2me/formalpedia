-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.dn_six_eigenvalues_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:32:57.080473+00:00
-- url     : https://prove2.me/submissions/cdeaf635-0fb9-4b2c-be9a-fdaf1a8e5929

theorem solution (n : Int) :
    let V := 2 * n * (n - 1)
    let smD := V - 1
    let T0D := (8 * n * n - 33 * n + 32) * V - smD
    let T1D := 2 * (n - 3) * V - smD
    let T2D := -(3 * n - 4) * V - smD
    let T3D := -2 * (n - 2) * (n - 2) * V - smD
    let T4D := 2 * (n - 2) * V - smD
    let T5D := (n - 2) * V - smD
    -- 1. Constant mode 1 (mult 1): lambda_0 = (2n - 5)/4 + 1/(2n(n-1))
    T0D + T1D + 2 * (n - 3) * T2D + T3D + T4D + 2 * (n - 3) * T5D
      = ((2 * n - 5) * V + 4) * (n - 2) ∧
    -- 2. Coordinate-pair sign-odd invariant mode (mult 1): lambda_1 = (2n - 1)/4
    T0D + T1D + 2 * (n - 3) * T2D - T3D - T4D - 2 * (n - 3) * T5D
      = (2 * n - 1) * V * (n - 2) ∧
    -- 3. Sign-odd k-modes (mult n - 2): lambda_2 = (6n - 17)/4
    T0D - T1D + T3D - T4D = (6 * n - 17) * V * (n - 2) ∧
    -- 4. Sign-even traceless k-modes, symmetric (mult n - 3): lambda_3 = (6n - 5)/4
    T0D + T1D - 2 * T2D + T3D + T4D - 2 * T5D = (6 * n - 5) * V * (n - 2) ∧
    -- 5. Sign-odd k-modes, antisymmetric (mult n - 2): lambda_4 = (10n - 21)/4
    T0D - T1D - T3D + T4D = (10 * n - 21) * V * (n - 2) ∧
    -- 6. Sign-even traceless k-modes, antisymmetric (mult n - 3): lambda_5 = (10n - 13)/4
    T0D + T1D - 2 * T2D - T3D - T4D + 2 * T5D = (10 * n - 13) * V * (n - 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
