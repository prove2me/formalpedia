-- Prove2me | Theorems.hex_24.hex_88.Thm_PI_UnitaryApproxFinWork_ea_artinian
-- name    : PI.UnitaryApproxFinWork.ea_artinian
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T08:31:20.976051+00:00
-- url     : https://prove2.me/theorems/248864c5-0bf0-43a1-be69-be623e656da2
-- title:
--   Unitary Approx Fin Work: ea artinian
-- statement:
--   The Unitary Approx Fin Work construction uses the ea artinian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryApproximation/EigenvalueAvoidance.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryApproximation/EigenvalueAvoidance.lean#L48-L57

import Mathlib
import Definitions.hex_42.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryApproximation_WeakApproxF
import Definitions.hex_b2.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryApproximation_EigenvalueAvoidance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open PI PI.UnitaryApproxFinWork

theorem PI.UnitaryApproxFinWork.ea_artinian {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) : IsArtinianRing (E ⊗[F] v.adicCompletion F) := by sorry
