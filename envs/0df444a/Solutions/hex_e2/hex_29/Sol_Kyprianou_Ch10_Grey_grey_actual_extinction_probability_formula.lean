-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.grey_actual_extinction_probability_formula
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:09:49.609178+00:00
-- url     : https://prove2.me/submissions/ccec3426-a566-4efc-8aba-1fe3b3ed6f8b

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_af.hex_72.Thm_Kyprianou_Ch10_Grey_actual_finite_extinction_equals_integer_zero_supremum
import Theorems.hex_6c.hex_87.Thm_Kyprianou_Ch10_Grey_largest_mechanism_root_exists_and_tail_positive
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_76.hex_c8.Thm_Kyprianou_Ch10_Grey_cumulant_lower_bound_at_root
import Theorems.hex_67.hex_7a.Thm_Kyprianou_Ch10_Grey_grey_tail_finite_above_largest_root
import Theorems.hex_b5.hex_c8.Thm_Kyprianou_Ch10_Grey_cumulant_below_level_with_finite_reciprocal_tail
import Theorems.hex_cf.hex_ea.Thm_Kyprianou_Ch10_Grey_laplace_parameter_infinity_recovers_zero_mass

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction extinctionProbability MechanismGrows GreyAtInfinity inversePositiveMechanism)
open Kyprianou.Ch10.Grey

theorem solution {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hM : HasPathMarkov Y) (hCd : HasCadlagPaths Y)
    (hY : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (hg : MechanismGrows T) (hG : GreyAtInfinity T) (x : Time) :
    extinctionProbability Y x =
      Immigration.expNegExtended ((Progeny.rightmostRoot (Mechanism.psi T)) * (x : Mass)) := by
  obtain ⟨r,hr,hRoot,hpos⟩ := largest_mechanism_root_exists_and_tail_positive T hk hg
  have hY' := hY
  obtain ⟨u,hu,hL⟩ := hY
  let F : ℝ → Mass := fun b => ENNReal.ofReal (Real.exp (-(b * (x : ℝ))))
  have hF : Continuous F := ENNReal.continuous_ofReal.comp (by fun_prop)
  have hLap (t θ : Time) : laplace Y x t θ = F (u (t : ℝ) θ) := by
    simp [F,hL,expNegMass,Real.coe_toNNReal _ (hu.2 _ t.coe_nonneg θ).1]
  have hAnti : Antitone F := fun a b hab =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hab x.coe_nonneg)))
  rw [hRoot,Immigration.expNegExtended, if_neg (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)]
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]
  change extinctionProbability Y x = F (r : ℝ)
  apply le_antisymm
  · rw [actual_finite_extinction_equals_integer_zero_supremum Y T hM hCd hY' x]
    apply iSup_le
    intro n
    let t : Time := (n : Time) + 1
    exact le_of_tendsto (laplace_parameter_infinity_recovers_zero_mass Y x t)
      ((cumulant_lower_bound_at_root T u hu r hr t).mono (fun θ hθ => by
        rw [hLap]; exact hAnti hθ))
  · have hLower (b : ℝ) (hb : (r : ℝ) < b) : F b ≤ extinctionProbability Y x := by
      let a := ((r : ℝ) + b) / 2
      have hra : (r : ℝ) < a := by dsimp [a]; linarith
      have hab : a < b := by dsimp [a]; linarith
      have hψ := (branching_psi_continuous_convex T).2.1.comp continuous_real_toNNReal
      have hpos' (v : ℝ) (hv : (r : ℝ) < v) : 0 < Mechanism.psi T (Real.toNNReal v) := by
        apply hpos
        exact Real.lt_toNNReal_iff_coe_lt.mpr hv
      let L := ∫⁻ v in Ici a, inversePositiveMechanism T (Real.toNNReal v) ∂(volume : Measure ℝ)
      have hLf : L < ⊤ := grey_tail_finite_above_largest_root T (r : ℝ) a hra hψ hpos' hG
      let t : Time := Real.toNNReal (L.toReal + 1)
      have ht0 : 0 < L.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := L)]
      have ht : 0 < t := Real.toNNReal_pos.mpr ht0
      have hLt : L < ENNReal.ofReal (t : ℝ) := by
        rw [show (t : ℝ) = L.toReal + 1 from Real.coe_toNNReal _ ht0.le]
        exact (ENNReal.ofReal_toReal hLf.ne).symm.trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff ht0).mpr (lt_add_one _))
      have hBound (θ : Time) : u (t : ℝ) θ ≤ b :=
        (cumulant_below_level_with_finite_reciprocal_tail T u hu θ t.coe_nonneg hab hψ
          (fun v hv => hpos' v (hra.trans_le hv)) hLt).le
      have hObs : F b ≤ Y.law x {w | Y.process t w = 0} :=
        ge_of_tendsto' (laplace_parameter_infinity_recovers_zero_mass Y x t)
          fun θ => by rw [hLap]; exact hAnti (hBound θ)
      exact hObs.trans (measure_mono (μ := Y.law x) (fun w hw => by
        have hmem : (t : Mass) ∈ {v : Mass | v ≠ ⊤ ∧ 0 < v ∧ Y.process v.toNNReal w = 0} := by
          simp only [mem_ofPred_eq,ENNReal.coe_pos,ENNReal.toNNReal_coe]
          exact ⟨ENNReal.coe_ne_top,ht,hw⟩
        exact lt_of_le_of_lt (sInf_le hmem) ENNReal.coe_lt_top))
    exact le_of_tendsto (hF.continuousWithinAt (s := Ioi (r : ℝ)))
      (Filter.mem_of_superset self_mem_nhdsWithin fun b hb => hLower b hb)
