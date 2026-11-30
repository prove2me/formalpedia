-- Prove2me | Theorems.hex_30.hex_9d.Thm_PI_EntAtD_W_lap_apply
-- name    : PI.EntAtD.W.lap_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:42:41.092429+00:00
-- url     : https://prove2.me/theorems/309d6a88-9c81-5ce6-8569-94be7760a561
-- title:
--   W: lap apply
-- statement:
--   The W construction uses the lap apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/LapForms.lean#L79-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/LapForms.lean#L79-L83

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

theorem PI.EntAtD.W.lap_apply (t : H) (P : PolyXZ H N0 N1) :
    lapT N0 N1 t P = ∑ a : Fin N0, ∑ b : Fin N1,
      pderiv (Sum.inr ((false, t), a, b)) (pderiv (Sum.inr ((true, t), a, b)) P) := by sorry
