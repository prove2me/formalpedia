-- Prove2me | Theorems.hex_13.hex_e2.Thm_MassDataMassesW_Abs_meas_eq_lint_cnt
-- name    : MassDataMassesW.Abs.meas_eq_lint_cnt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:53:52.844522+00:00
-- url     : https://prove2.me/theorems/13e28e81-b79b-5704-8f79-b4515257dc5b
-- title:
--   Abs: meas eq lint cnt
-- statement:
--   The Abs construction uses the meas eq lint cnt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/UnfAbs.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/UnfAbs.lean#L15-L23

import Mathlib
import Definitions.hex_e8.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_UnfoldAbs
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_b7.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_UnfAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Pointwise
open MassDataMassesW MassDataMassesW.Abs
variable {G Gf : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
  [Group Gf] [MeasurableSpace Gf] [MeasurableMul Gf]

theorem MassDataMassesW.Abs.meas_eq_lint_cnt {Γ : Subgroup G} [Countable Γ] {μ : Measure G} [μ.IsMulLeftInvariant]
    {𝓕 : Set G} (h : IsFundamentalDomain Γ 𝓕 μ) {A : Set G} (hA : MeasurableSet A) :
    μ A = ∫⁻ g in 𝓕, PI.VolStabSW.cntN Γ A g ∂μ := by sorry
