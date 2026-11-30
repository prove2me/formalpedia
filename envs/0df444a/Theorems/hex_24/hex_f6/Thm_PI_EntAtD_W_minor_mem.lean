-- Prove2me | Theorems.hex_24.hex_f6.Thm_PI_EntAtD_W_minor_mem
-- name    : PI.EntAtD.W.minor_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:42:39.051134+00:00
-- url     : https://prove2.me/theorems/24f6ed01-bbce-521b-ab90-c56fc5e12491
-- title:
--   W: minor mem
-- statement:
--   The W construction uses the minor mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/LapForms.lean#L312-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/LapForms.lean#L312-L335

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

theorem PI.EntAtD.W.minor_mem (t : H) (p : ℕ) (hp : 0 < p) (I : Fin p ↪o Fin N1) :
    minorXZ (Lt := Bool × H) N0 N1 (false, t) p I ∈ MS t (p - 1) 1 := by sorry
