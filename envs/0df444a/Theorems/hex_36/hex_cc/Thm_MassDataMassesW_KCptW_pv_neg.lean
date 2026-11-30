-- Prove2me | Theorems.hex_36.hex_cc.Thm_MassDataMassesW_KCptW_pv_neg
-- name    : MassDataMassesW.KCptW.pv_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:57:41.26285+00:00
-- url     : https://prove2.me/theorems/36cc0414-98f1-54b2-9f4e-22d0f2c62c6d
-- title:
--   KCpt W: pv neg
-- statement:
--   The KCpt W construction uses the pv neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/LatHat.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/LatHat.lean#L39-L40

import Definitions.hex_f6.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsCompactStabGLHat
import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
import Definitions.hex_17.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_LatHat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.KCptW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation MassDataLevelSSteps.LatTop MassDataLevelSSteps Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem MassDataMassesW.KCptW.pv_neg (v : HeightOneSpectrum (𝓞 F)) (x : Fin n → Af F ⊗[F] E) : pv v (-x) = -pv v x := by sorry
