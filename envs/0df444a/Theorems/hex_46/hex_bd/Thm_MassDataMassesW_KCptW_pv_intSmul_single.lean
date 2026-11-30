-- Prove2me | Theorems.hex_46.hex_bd.Thm_MassDataMassesW_KCptW_pv_intSmul_single
-- name    : MassDataMassesW.KCptW.pv_intSmul_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:54:02.183735+00:00
-- url     : https://prove2.me/theorems/46bd1351-fda5-5e52-a6be-4fccd9bed671
-- title:
--   KCpt W: pv int Smul single
-- statement:
--   The KCpt W construction uses the pv int Smul single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/IsCompactStabGLHat.lean#L70-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/IsCompactStabGLHat.lean#L70-L77

import Definitions.hex_63.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_TensLiftSelf
import Definitions.hex_f6.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsCompactStabGLHat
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

theorem MassDataMassesW.KCptW.pv_intSmul_single (v : HeightOneSpectrum (𝓞 F)) (N : ℤ) (j : Fin n) :
    pv v ((N : F) • (Pi.single j 1 : Fin n → Af F ⊗[F] E)) = ratV (F := F) (Fv F v) (N • (Pi.single j (1 : E) : Fin n → E)) := by sorry
