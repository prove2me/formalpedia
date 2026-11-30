-- Prove2me | Theorems.hex_38.hex_06.Thm_PI_VolStabS_SdUniqW_continuous_psiV
-- name    : PI.VolStabS.SdUniqW.continuous_psiV
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:01:26.35096+00:00
-- url     : https://prove2.me/theorems/3806d9bc-2a07-5a58-b10a-0aa8ea9ad32d
-- title:
--   Sd Uniq W: continuous psi V
-- statement:
--   The Sd Uniq W construction uses the continuous psi V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/SdUniq.lean#L293-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/SdUniq.lean#L293-L298

import Mathlib
import Definitions.hex_8f.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProd
import Definitions.hex_ff.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensTop
import Definitions.hex_ed.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibV
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_50.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SdUniq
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
open PI.VolStabS.SdUniqW
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.AdicCompletionValuation
  PI.VolFromSW
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem PI.VolStabS.SdUniqW.continuous_psiV (ψ : AddChar (AF F) ℂ) (hψ : Continuous ψ) (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (psiV F ψ v) := by sorry
