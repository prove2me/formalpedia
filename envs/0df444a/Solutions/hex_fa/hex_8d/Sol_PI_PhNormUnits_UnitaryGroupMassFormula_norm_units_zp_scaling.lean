-- Prove2me | solution 1 for PI.PhNormUnits.UnitaryGroupMassFormula.norm_units_zp_scaling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:07:00.321886+00:00
-- url     : https://prove2.me/submissions/b9b59763-3f59-4ce2-b78a-ecf8aaa710d8

import Mathlib
import Definitions.hex_41.hex_8d.Def_Formalism_PeriodIntegrals_PhNormUnits
import Definitions.hex_a7.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_Development
import Definitions.hex_99.hex_73.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTerBis
import Definitions.hex_a7.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_NormUnitsSubstitution
import Theorems.hex_4b.hex_7d.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_PAdicPowerSeriesCoefficients_simeq_refl
import Theorems.hex_12.hex_1b.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_PAdicPowerSeriesCoefficients_simeq_add
import Theorems.hex_b4.hex_9b.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_PAdicPowerSeriesCoefficients_simeq_iff_sub
import Theorems.hex_98.hex_7f.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_norm_units_closed_form
import Theorems.hex_07.hex_49.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_natCast_dense_p_adic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Filter Topology
open PI PI.PhNormUnits PI.PhNormUnits.UnitaryGroupMassFormula
open PI.PhNormUnits
open PAdicPowerSeriesCoefficients
namespace PI.PhNormUnits.UnitaryGroupMassFormula
theorem _root_.solution : CalcZpScale := by
  intro p _ σ f g n h
  have hD : Simeq (f - g) 0 := simeq_iff_sub.1 h
  have hm : ∀ m : ℕ, Simeq (MvPowerSeries.C (m : ℂ_[p]) * (f - g)) 0 := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, map_zero, zero_mul]
      exact simeq_refl _
    | succ m ih =>
      have := simeq_add ih hD
      rw [add_zero] at this
      convert this using 1
      push_cast
      rw [map_add, map_one]
      ring
  obtain ⟨u, hu⟩ := natCast_dense_p_adic p n
  have hlim := (norm_units_closed_form p σ (fun k => MvPowerSeries.C (u k : ℂ_[p]) * (f - g))
    (MvPowerSeries.C (zc n) * (f - g)) (fun e => by
      simp only [MvPowerSeries.coeff_C_mul]
      exact hu.mul_const _)).1 (fun k => hm (u k))
  rw [simeq_iff_sub, ← mul_sub]
  exact hlim
end PI.PhNormUnits.UnitaryGroupMassFormula
