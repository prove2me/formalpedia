-- Prove2me | Theorems.hex_47.hex_60.Thm_PI_VolStabS_VolAAW_ev_int
-- name    : PI.VolStabS.VolAAW.ev_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:33:47.037201+00:00
-- url     : https://prove2.me/theorems/4760b90a-453d-57ec-b943-f2c76c30efb4
-- title:
--   Vol AAW: ev int
-- statement:
--   The Vol AAW construction uses the ev int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensVolA.lean#L88-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensVolA.lean#L88-L96

import Mathlib
import Definitions.hex_50.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SdUniq
import Definitions.hex_6a.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensVolA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open PI.VolStabS.VolAAW
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes SdUniqW
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem PI.VolStabS.VolAAW.ev_int (f : F) :
    ∀ᶠ v in cofinite, algebraMap F (Fv F v) f ∈ (v.adicCompletionIntegers F) := by sorry
