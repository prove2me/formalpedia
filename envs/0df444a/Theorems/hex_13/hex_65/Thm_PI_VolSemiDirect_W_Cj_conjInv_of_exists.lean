-- Prove2me | Theorems.hex_13.hex_65.Thm_PI_VolSemiDirect_W_Cj_conjInv_of_exists
-- name    : PI.VolSemiDirect.W.Cj.conjInv_of_exists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:30:55.121979+00:00
-- url     : https://prove2.me/theorems/1365ac4f-1b62-561b-a9a1-410261755b43
-- title:
--   Cj: conj Inv of exists
-- statement:
--   The Cj construction uses the conj Inv of exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ConjInvOfExists.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ConjInvOfExists.lean#L23-L31

import Mathlib
import Definitions.hex_36.hex_54.Def_Formalism_PeriodIntegrals_VolSemiDirect
import Definitions.hex_5c.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ClosedStep
import Definitions.hex_fd.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_SubgroupLocallyCompactHolds
import Definitions.hex_a7.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_LocallyCompactAdelicUnitary
import Definitions.hex_ec.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_DiscAll
import Definitions.hex_a5.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ConjInvOfExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.Cj
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct

theorem PI.VolSemiDirect.W.Cj.conjInv_of_exists {X : Type} [Group X] [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (N H : Subgroup X) (hN : LCSC N)
    (hex : ∀ h ∈ H, ∃ μ0 : Measure N, μ0.IsHaarMeasure ∧ ∀ f : X → ENNReal, Measurable f →
      ∫⁻ n, f (h * (n : X) * h⁻¹) ∂μ0 = ∫⁻ n, f (n : X) ∂μ0) : ConjInv N H := by sorry
