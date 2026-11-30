-- Prove2me | Theorems.hex_02.hex_60.Thm_PI_Dv_GLatHermW_star_map_trace_rep
-- name    : PI.Dv.GLatHermW.star_map_trace_rep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T05:27:13.484494+00:00
-- url     : https://prove2.me/theorems/02607158-de09-4a61-a095-0e62da1236a8
-- title:
--   GLat Herm W: star map trace rep
-- statement:
--   The GLat Herm W construction uses the star map trace rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianGroupLattices/StarMapTraceOfPowEqOne.lean#L64-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianGroupLattices/StarMapTraceOfPowEqOne.lean#L64-L74

import Mathlib
import Definitions.hex_77.hex_1a.Def_Formalism_PeriodIntegrals_SameFormAllLevels
import Definitions.hex_e7.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianGroupLattices_StarMapTraceOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.GLatHermW
open Matrix
open scoped ComplexOrder

theorem PI.Dv.GLatHermW.star_map_trace_rep {K : Type} [Field K] {G : Type} [Group G] [Fintype G]
    {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W] (σ : K →+* ℂ)
    (τ : Representation K G W) (g : G) :
    star (σ (LinearMap.trace K W (τ g))) = σ (LinearMap.trace K W (τ g⁻¹)) := by sorry
