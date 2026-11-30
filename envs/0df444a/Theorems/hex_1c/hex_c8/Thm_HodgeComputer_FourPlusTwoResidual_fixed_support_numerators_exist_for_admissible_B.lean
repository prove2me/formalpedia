-- Prove2me | Theorems.hex_1c.hex_c8.Thm_HodgeComputer_FourPlusTwoResidual_fixed_support_numerators_exist_for_admissible_B
-- name    : HodgeComputer.FourPlusTwoResidual.fixed_support_numerators_exist_for_admissible_B
-- status  : Open
-- author  : @pageman
-- created : 2026-11-28T09:48:20.040882+00:00
-- url     : https://prove2.me/theorems/1cc8aea6-9543-4b78-9d59-1e04ef4e91f5
-- title:
--   Fixed-support numerators for an admissible affine denominator
-- statement:
--   **Claim (L9 residual).** Given admissible $B$ ($B\neq0$, $h\nmid B$), there exist $n$ and numerators $N$ solving `FixedSupportEquation`.
--
--   **Donors (Hexagon):** math.AC Macaulay; cs.SC syzygy; math.AG swept support (deg $\ge 361$). Low-degree ansätze empty.

import Definitions.hex_c7.hex_8c.Def_HodgeComputerFourPlusTwoRationalCurrent

set_option autoImplicit false
noncomputable section

theorem HodgeComputer.FourPlusTwoResidual.fixed_support_numerators_exist_for_admissible_B
    (B : MvPolynomial (Fin 3) ℂ) (hB0 : B ≠ 0)
    (hcop : ¬(HodgeComputer.FourPlusTwoResidual.affineCore ∣ B)) :
    ∃ (n : ℕ) (N : Fin 3 → MvPolynomial (Fin 3) ℂ),
      HodgeComputer.FourPlusTwoResidual.FixedSupportEquation B n N := by sorry
