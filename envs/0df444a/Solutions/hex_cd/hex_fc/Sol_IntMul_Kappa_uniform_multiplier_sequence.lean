-- Prove2me | solution 1 for IntMul.Kappa.uniform_multiplier_sequence
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-01T00:02:27.775787+00:00
-- url     : https://prove2.me/submissions/db013025-557b-4bf7-ba5f-aff66035f481
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_9c.hex_e8.Def_IntMul_ParamMachine
import Theorems.hex_fb.hex_0d.Thm_IntMul_Kappa_fixed_exponent_parameterized_machine
import Theorems.hex_a6.hex_d0.Thm_IntMul_Kappa_scheduler_of_parameterized_machine

/-- The "one machine for all fixed exponents" theorem, obtained by applying the
weighted universal search of Section 6.3 to the parameterized fixed-exponent
interpreter of Theorem 5.1 / Section 6.1–6.2. -/
theorem solution :
    ∃ M : IntMul.MultitapeTM,
      (∀ n : ℕ, 1 ≤ n → ∃ T : ℝ, IntMul.MultipliesAt M n T) ∧
      (∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          IntMul.MultipliesAt M n
            (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^
              ((1 / 2 : ℝ) + 1 / (j + 2)))) := by
  obtain ⟨U, paramTape, hparamIn, hparamOut, hcorrect, hbound⟩ :=
    IntMul.Kappa.fixed_exponent_parameterized_machine
  exact IntMul.Kappa.scheduler_of_parameterized_machine U paramTape
    ⟨hparamIn, hparamOut⟩ hcorrect hbound
