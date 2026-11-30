-- Prove2me | Theorems.hex_06.hex_73.Thm_CompanionTheory_LimBd_URep_UnitaryRep_continuous_inner_orbit
-- name    : CompanionTheory.LimBd.URep.UnitaryRep.continuous_inner_orbit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T11:15:45.548335+00:00
-- url     : https://prove2.me/theorems/067375ff-714d-5152-91cc-a61e0980ed08
-- title:
--   Unitary Rep: continuous inner orbit
-- statement:
--   The Unitary Rep construction uses the continuous inner orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SchurLimitBounds/SchurOrthogonality/URepBasic.lean#L155-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SchurLimitBounds/SchurOrthogonality/URepBasic.lean#L155-L156

import Mathlib
import Definitions.hex_db.hex_08.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_SchurOrthogonality_URepBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.LimBd CompanionTheory.LimBd.URep
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap Filter Topology
open CompanionTheory.LimBd.URep.UnitaryRep
variable {G : Type*} [Group G] [TopologicalSpace G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
variable (π : UnitaryRep G H)

theorem CompanionTheory.LimBd.URep.UnitaryRep.continuous_inner_orbit (v w : H) : Continuous fun g => ⟪π g v, w⟫_ℂ := by sorry
