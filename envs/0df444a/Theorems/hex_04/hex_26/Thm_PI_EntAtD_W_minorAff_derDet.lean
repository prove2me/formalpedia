-- Prove2me | Theorems.hex_04.hex_26.Thm_PI_EntAtD_W_minorAff_derDet
-- name    : PI.EntAtD.W.minorAff_derDet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:43:02.117512+00:00
-- url     : https://prove2.me/theorems/04260ff8-2f94-5d47-9d53-628a94c93403
-- title:
--   W: minor Aff der Det
-- statement:
--   The W construction uses the minor Aff der Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/MinorAff.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/MinorAff.lean#L28-L42

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_59.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_MinorAff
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
open PI.EntAtD
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

theorem PI.EntAtD.W.minorAff_derDet (D : Derivation R A A) {k : ℕ} (M : Matrix (Fin k) (Fin k) A) :
    D M.det = ∑ i, (M.updateCol i (fun r => D (M r i))).det := by sorry
