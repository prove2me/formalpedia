-- Prove2me | solution 1 for CVQKD.Discrete.closed_integrated_branch
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:44:43.898488+00:00
-- url     : https://prove2.me/submissions/daf3cb51-cb65-4ea1-a5d6-63f5bd573728

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_83.hex_16.Thm_CVQKD_Discrete_ScoreTest_charge_accepted
import Theorems.hex_20.hex_d8.Thm_CVQKD_Discrete_ScoreTest_profile_cost
import Theorems.hex_c7.hex_b3.Thm_CVQKD_Discrete_fieldPrice_invariant
import Theorems.hex_62.hex_b8.Thm_CVQKD_Discrete_measurable_upperDensity
import Theorems.hex_2d.hex_76.Thm_CVQKD_Discrete_rotated_tensor_score

noncomputable section

section
/-! A zero Alice coefficient allows a Bob-only energy test. Its weight factors
out of the existing unweighted frame estimate at each fixed Bob record. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution
variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

private theorem closed_tensor_score {s h : ℝ} (hs : 0 ≤ s) (a : ℝ) (ha : a ^ 2 ≤ h)
    (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) (y : Outcome n)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hL : ∀ i, ‖(phasedMap s h a (y i) q L).comp (scoreFactor m s h a (y i))‖ ^ 2 ≤ c i)
    (ψ : EveSpace (Occupation (ABModes n)) H) (R : H →L[ℂ] H) (U : ModeUnitary n) :
    ∑ r, samplePrice s h a q (WithLp.ofLp y) r *
      mass (R (eveBra (abAction n U (recordSample L r y)) ψ)) ≤
      (∏ i, ENNReal.ofReal (c i)) * ∫⁻ x : Outcome n, fieldPrice s h a (WithLp.ofLp y)
        (WithLp.ofLp x) * mass (R (recordVector ψ (recordAction n U (x,y)))) := by
  by_cases hh : 0 < h
  · exact rotated_tensor_score hs hh a q L y c hc hL ψ R U
  have hh0 : h = 0 := by nlinarith
  have ha0 : a = 0 := by nlinarith
  subst h a
  have hL0 : ∀ i, ‖(phasedMap 0 1 0 (y i) q L).comp (scoreFactor m 0 1 0 (y i))‖ ^ 2 ≤ c i := by
    simpa [phasedMap,scoreW,scoreFactor,scoreShift] using hL
  have he := rotated_tensor_score (le_refl 0) zero_lt_one 0 q L y c hc hL0 ψ R U
  let d := ∏ i, ENNReal.ofReal (Real.exp (-s * ‖y i‖ ^ 2))
  have hsamp (r : Fin n → Fin m) : samplePrice s 0 0 q (WithLp.ofLp y) r =
      d * samplePrice 0 1 0 q (WithLp.ofLp y) r := by
    simp [samplePrice,scoreWeight,opticalScore,d]
  have hw (x : Fin n → ℂ) : fieldPrice s 0 0 (WithLp.ofLp y) x =
      d * fieldPrice 0 1 0 (WithLp.ofLp y) x := by
    unfold fieldPrice d
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp [scoreWeight,opticalScore,mul_comm]
  have hd : d ≠ ⊤ := ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
  simp_rw [hsamp, hw, mul_assoc d]
  rw [← Finset.mul_sum, lintegral_const_mul' _ _ hd, mul_left_comm _ d]
  exact mul_le_mul_right he d

private theorem closed_branchDensity_le (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : T.a ^ 2 ≤ T.h)
    (L : Levels m →L[ℂ] Levels m) (hL : T.DiskBound s L)
    (U : ModeUnitary n) (ψ : Joint n H) (R : H →L[ℂ] H) (y : Outcome n) :
    branchDensity T L U ψ R y ≤ ENNReal.ofReal (Real.exp (T.exponent s)) *
      ∫⁻ x : Outcome n, upperDensity s T.h T.a ψ R (recordAction n U (x,y)) := by
  by_cases hy : T.profile y
  · have hrow := closed_tensor_score hs T.a ha T.q L y (fun i => Real.exp (T.price (y i)))
      (fun _ => (Real.exp_pos _).le) (fun i => hL (y i) (hy.1 i)) ψ R U
    refine (T.charge_accepted hs y (fun r z => mass (R (sampleVector L U ψ r z)))).trans ?_
    rw [ScoreTest.exponent, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    apply mul_le_mul_right
    refine hrow.trans (mul_le_mul' (T.profile_cost y hy) (le_of_eq ?_))
    apply lintegral_congr
    intro x
    unfold upperDensity
    change _ = fieldPrice s T.h T.a (WithLp.ofLp (outcomeAction n U y))
      (WithLp.ofLp (outcomeAction n U x)) * _
    rw [fieldPrice_invariant]
  · have hzero (r : Fin n → Fin m) : y ∉ T.accepted r := fun h => hy h.1
    simp only [branchDensity, Set.indicator_of_notMem (hzero _), Finset.sum_const_zero]
    exact bot_le
end CVQKD.Discrete
end

/-! A zero Alice coefficient allows a Bob-only energy test. Its weight factors
out of the existing unweighted frame estimate at each fixed Bob record. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution
variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem solution (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : T.a ^ 2 ≤ T.h)
    (L : Levels m →L[ℂ] Levels m) (hL : T.DiskBound s L)
    (U : ModeUnitary n) (ψ : Joint n H) (R : H →L[ℂ] H) :
    (∫⁻ y, branchDensity T L U ψ R y) ≤ ENNReal.ofReal (Real.exp (T.exponent s)) *
      ∫⁻ z, upperDensity s T.h T.a ψ R z ∂volume.prod volume := by
  refine (lintegral_mono (closed_branchDensity_le T hs ha L hL U ψ R)).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    rotate_integral U (measurable_upperDensity _ _ _ ψ R)]
