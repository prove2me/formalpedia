-- Prove2me | Theorems.hex_24.hex_9d.Thm_PI_EntAtD_W_lap_mul
-- name    : PI.EntAtD.W.lap_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:42:40.857391+00:00
-- url     : https://prove2.me/theorems/249de108-e1e1-56b2-b520-ef7599fad998
-- title:
--   W: lap mul
-- statement:
--   The W construction uses the lap mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/LapForms.lean#L123-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/LapForms.lean#L123-L136

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_56.hex_24.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MsMul
import Definitions.hex_44.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_LapForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD MvPolynomial
variable {H : Type} {N0 N1 : ℕ}

theorem PI.EntAtD.W.lap_mul (t : H) (f h : PolyXZ H N0 N1)
    (hf : ∀ a b, pderiv (Sum.inr ((true, t), a, b)) f = 0)
    (hh : ∀ a b, pderiv (Sum.inr ((false, t), a, b)) h = 0) :
    lapT N0 N1 t (f * h) = ∑ a : Fin N0, ∑ b : Fin N1,
      pderiv (Sum.inr ((false, t), a, b)) f * pderiv (Sum.inr ((true, t), a, b)) h := by sorry
