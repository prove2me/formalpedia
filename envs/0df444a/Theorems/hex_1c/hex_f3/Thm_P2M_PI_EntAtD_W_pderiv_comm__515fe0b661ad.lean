-- Prove2me | Theorems.hex_1c.hex_f3.Thm_P2M_PI_EntAtD_W_pderiv_comm__515fe0b661ad
-- name    : P2M_PI_EntAtD_W_pderiv_comm__515fe0b661ad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:24:36.773873+00:00
-- url     : https://prove2.me/theorems/1cf3afe3-97a2-4788-8f76-f75f79f60c69
-- title:
--   P2 M PI Ent At D W pderiv comm  515fe0b661ad: P2 M PI Ent At D W pderiv comm  515fe0b661ad
-- statement:
--   The P2 M PI Ent At D W pderiv comm  515fe0b661ad construction uses the P2 M PI Ent At D W pderiv comm  515fe0b661ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/LapForms.lean#L25-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/LapForms.lean#L25-L41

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

theorem P2M_PI_EntAtD_W_pderiv_comm__515fe0b661ad (i j : XZ (Bool × H) N0 N1) (P : PolyXZ H N0 N1) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by sorry

alias «PI».«EntAtD».«W».«pderiv_comm'» := P2M_PI_EntAtD_W_pderiv_comm__515fe0b661ad
