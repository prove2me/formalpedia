-- Prove2me | Theorems.hex_24.hex_6a.Thm_PI_ET_factorial_mul_det
-- name    : PI.ET.factorial_mul_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T05:29:12.394549+00:00
-- url     : https://prove2.me/theorems/246a333f-4c91-5570-a204-db7665e3dd06
-- title:
--   ET: factorial mul det
-- statement:
--   The ET construction uses the factorial mul det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ExponentialTriangular/ProdLeOfInjective.lean#L24-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ExponentialTriangular/ProdLeOfInjective.lean#L24-L63

import Mathlib
import Definitions.hex_d4.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExponentialTriangular_SortedSpec
import Definitions.hex_01.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExponentialTriangular_ProdLeOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open PI PI.ET

theorem PI.ET.factorial_mul_det (k n : ℕ) (q : Fin n → ℂ) (V : Matrix (Fin n) (Fin k) ℂ) :
    (k.factorial : ℂ) * (Vᴴ * diagonal q * V).det =
      ∑ f : Fin k → Fin n, (∏ i, q (f i)) *
        ((V.submatrix f id).det * star (V.submatrix f id).det) := by sorry
