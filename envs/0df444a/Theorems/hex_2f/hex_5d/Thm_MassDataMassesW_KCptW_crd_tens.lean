-- Prove2me | Theorems.hex_2f.hex_5d.Thm_MassDataMassesW_KCptW_crd_tens
-- name    : MassDataMassesW.KCptW.crd_tens
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:54:03.520847+00:00
-- url     : https://prove2.me/theorems/2f5d3ffb-ff9c-57fb-ae90-159b1dc32e9c
-- title:
--   KCpt W: crd tens
-- statement:
--   The KCpt W construction uses the crd tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/AlgebraMapMemOv.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/AlgebraMapMemOv.lean#L18-L27

import Definitions.hex_3d.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsCompactOhat
import Definitions.hex_86.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_AlgebraMapMemOv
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]

theorem MassDataMassesW.KCptW.crd_tens {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R')
    (z : R ⊗[F] E) (k : Fin (Module.finrank F E)) : crd R' (tensMap (E := E) φ z) k = φ (crd R z k) := by sorry
