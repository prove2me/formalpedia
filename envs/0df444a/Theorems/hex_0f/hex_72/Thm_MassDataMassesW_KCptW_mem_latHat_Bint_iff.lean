-- Prove2me | Theorems.hex_0f.hex_72.Thm_MassDataMassesW_KCptW_mem_latHat_Bint_iff
-- name    : MassDataMassesW.KCptW.mem_latHat_Bint_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:54:02.637457+00:00
-- url     : https://prove2.me/theorems/0f725043-d21f-5d3a-a00d-21ca857d15c9
-- title:
--   KCpt W: mem lat Hat Bint iff
-- statement:
--   The KCpt W construction uses the mem lat Hat Bint iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/ContinuousCrdAllSymm.lean#L52-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/ContinuousCrdAllSymm.lean#L52-L83

import Definitions.hex_86.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_AlgebraMapMemOv
import Definitions.hex_f7.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ContinuousCrdAllSymm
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] {n : ℕ}

theorem MassDataMassesW.KCptW.mem_latHat_Bint_iff (x : Fin n → Af F ⊗[F] E) :
    x ∈ latHat (F := F) (Bint (F := F) (E := E) n) ↔ ∀ i k, crd (Af F) (x i) k ∈ Ohat F := by sorry
