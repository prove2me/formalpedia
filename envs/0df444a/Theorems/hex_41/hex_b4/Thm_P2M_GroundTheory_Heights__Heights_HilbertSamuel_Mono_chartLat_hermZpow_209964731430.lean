-- Prove2me | Theorems.hex_41.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_chartLat_hermZpow_209964731430
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_chartLat_hermZpow_209964731430
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:28.238153+00:00
-- url     : https://prove2.me/theorems/41b43cfc-c874-4b6d-b015-3cdfed4bcd31
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Mono chart Lat herm Zpow 209964731430: P2 M Ground Theory Heights  Heights Hilbert Samuel Mono chart Lat herm Zpow 209964731430
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Mono chart Lat herm Zpow 209964731430 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Mono chart Lat herm Zpow 209964731430 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L146-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L146-L158

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_chartLat_hermZpow_209964731430 (y : (Σ k, ι k) → Ω) (M : HermLine ι) (a m : ℕ) :
    chartLat y (Inter.hermZpow M a).a m = chartLat y M.a (a * m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Mono».«chartLat_hermZpow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_chartLat_hermZpow_209964731430
