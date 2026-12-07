-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise103Repair.exercise_10_3_extended_logarithmic_moment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T02:17:02.735103+00:00
-- url     : https://prove2.me/submissions/4af76019-d64a-46d1-b1e5-275726277cc2

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_28.hex_f2.Thm_Kyprianou_Ch10_Grey_branching_remainder_log_kernel
import Theorems.hex_87.hex_82.Thm_Kyprianou_Ch10_Grey_branching_remainder_log_moment_equiv
import Theorems.hex_f5.hex_9f.Thm_Kyprianou_Ch10_Grey_local_subcritical_reciprocal_integrability
import Theorems.hex_a6.hex_b2.Thm_Kyprianou_Ch10_Grey_finite_slope_iff_large_jump_first_moment

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey
open Kyprianou.Ch10.StageDExercises (FiniteXLogX)

theorem solution (T : Mechanism.Parameters) (hk : T.killing = 0)
    (ρ : ℝ) (hr : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hp : 0 < ρ) :
    (∀ θ : Time,
      (∫⁻ s in Ioc (0 : ℝ) (θ : ℝ),
        ENNReal.ofReal ((Mechanism.psi T s.toNNReal - ρ*s)/s^2) ∂volume) =
        ENNReal.ofReal ((T.gaussianVariance : ℝ)*(θ : ℝ)/2) +
          ∫⁻ z : Time, (z : Mass) * ENNReal.ofReal
            (∫ r in Ioc (0 : ℝ) ((θ : ℝ)*(z : ℝ)),
              (Real.exp (-r) - 1 + r) / r^2 ∂volume) ∂T.jumps) ∧
    (FiniteXLogX T ↔ ∃ ε : Time, 0 < ε ∧
      (∫⁻ s in Ioc (0 : ℝ) (ε : ℝ),
        ENNReal.ofReal (1/(ρ*s) - 1/Mechanism.psi T s.toNNReal) ∂volume) < ⊤) := by
  have hM := (finite_slope_iff_large_jump_first_moment T).mp ⟨ρ,hr⟩
  refine ⟨branching_remainder_log_kernel T hk hM ρ hr,?_⟩
  rw [local_subcritical_reciprocal_integrability T hk ρ hr hp]
  constructor
  · intro h
    exact ⟨1,zero_lt_one,(branching_remainder_log_moment_equiv T hk hM ρ hr 1 zero_lt_one).mpr h⟩
  · rintro ⟨ε,hε,h⟩
    exact (branching_remainder_log_moment_equiv T hk hM ρ hr ε hε).mp h
