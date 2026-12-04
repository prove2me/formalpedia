-- Prove2me | solution 1 for positiveDilationHomogeneityGivesPowerIntensityDensityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:58:40.263187+00:00
-- url     : https://prove2.me/submissions/0b09d16c-802e-489d-b1fa-c0b51bf7e090

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem dilationHomogeneityGivesPositiveTailPowerV1
    (Pi : Measure ℝ) (α : ℝ)
    (hScale : ∀ r : ℝ, 0 < r →
      Measure.map (fun z : ℝ => r*z) Pi = ENNReal.ofReal (r^α) • Pi) :
    ∀ v : ℝ, 0 < v → Pi (Ioi v) =
      ENNReal.ofReal (v^(-α)) * Pi (Ioi 1) := by
  intro v hv
  have hSet : (fun z : ℝ => v⁻¹*z) ⁻¹' Ioi (1:ℝ) = Ioi v := by
    ext z
    change 1 < v⁻¹*z ↔ v < z
    rw [← div_eq_inv_mul,lt_div_iff₀ hv,one_mul]
  have h := congrArg (fun μ : Measure ℝ => μ (Ioi 1)) (hScale v⁻¹ (inv_pos.mpr hv))
  rw [Measure.map_apply (by fun_prop : Measurable (fun z : ℝ => v⁻¹*z)) measurableSet_Ioi,
    hSet,Measure.smul_apply,smul_eq_mul,Real.inv_rpow hv.le,← Real.rpow_neg hv.le] at h
  exact h

private theorem stablePositivePowerDensityHasPowerTailsV1
    (α A v : ℝ) (hα : 0 < α) (hA : 0 ≤ A) (hv : 0 < v) :
    (∫⁻ z : ℝ in Ioi v, ENNReal.ofReal ((A*α)*z^(-α-1)) ∂volume) =
      ENNReal.ofReal (A*v^(-α)) := by
  have hp : -α-1 < -1 := by linarith
  have hi : IntegrableOn (fun z : ℝ => (A*α)*z^(-α-1)) (Ioi v) volume :=
    (integrableOn_Ioi_rpow_of_lt hp hv).const_mul (A*α)
  have hn : 0 ≤ᵐ[volume.restrict (Ioi v)] fun z : ℝ => (A*α)*z^(-α-1) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    exact mul_nonneg (mul_nonneg hA hα.le) (Real.rpow_nonneg (hv.trans hz).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_const_mul,integral_Ioi_rpow_of_lt hp hv]
  congr 1
  rw [show -α-1+1 = -α by ring]
  field_simp [hα.ne'] <;> ring

private theorem positiveMeasureRestrictionDeterminedByStrictTailsV1
    {ν ξ : Measure ℝ}
    (hfinite : ∀ x : ℝ, 0 < x → ν (Set.Ioi x) < ∞)
    (htail : ∀ x : ℝ, 0 < x → ν (Set.Ioi x) = ξ (Set.Ioi x)) :
    ν.restrict (Set.Ioi 0) = ξ.restrict (Set.Ioi 0) := by
  have hrestrict (r : ℝ) (hr : 0 < r) :
      ν.restrict (Set.Ioi r) = ξ.restrict (Set.Ioi r) := by
    letI : IsFiniteMeasure (ν.restrict (Set.Ioi r)) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hfinite r hr⟩
    apply Measure.ext_of_Iic
    intro a
    have htotal :
        (ν.restrict (Set.Ioi r)) Set.univ =
          (ξ.restrict (Set.Ioi r)) Set.univ := by
      simpa [Measure.restrict_apply_univ] using htail r hr
    have hupper :
        (ν.restrict (Set.Ioi r)) (Set.Ioi a) =
          (ξ.restrict (Set.Ioi r)) (Set.Ioi a) := by
      rw [Measure.restrict_apply measurableSet_Ioi,
        Measure.restrict_apply measurableSet_Ioi]
      simpa only [Set.Ioi_inter_Ioi] using
        htail (max a r) (hr.trans_le (le_max_right a r))
    have hνpartition := measure_add_measure_compl
      (μ := ν.restrict (Set.Ioi r)) (s := Set.Iic a) measurableSet_Iic
    have hξpartition := measure_add_measure_compl
      (μ := ξ.restrict (Set.Ioi r)) (s := Set.Iic a) measurableSet_Iic
    rw [Set.compl_Iic] at hνpartition hξpartition
    have hsum :
        (ν.restrict (Set.Ioi r)) (Set.Iic a) +
            (ξ.restrict (Set.Ioi r)) (Set.Ioi a) =
          (ξ.restrict (Set.Ioi r)) (Set.Iic a) +
            (ξ.restrict (Set.Ioi r)) (Set.Ioi a) := by
      calc
        _ = (ν.restrict (Set.Ioi r)) (Set.Iic a) +
            (ν.restrict (Set.Ioi r)) (Set.Ioi a) := by rw [hupper]
        _ = (ν.restrict (Set.Ioi r)) Set.univ := hνpartition
        _ = (ξ.restrict (Set.Ioi r)) Set.univ := htotal
        _ = _ := hξpartition.symm
    have hsum' :
        (ξ.restrict (Set.Ioi r)) (Set.Ioi a) +
            (ν.restrict (Set.Ioi r)) (Set.Iic a) =
          (ξ.restrict (Set.Ioi r)) (Set.Ioi a) +
            (ξ.restrict (Set.Ioi r)) (Set.Iic a) := by
      calc
        _ = (ν.restrict (Set.Ioi r)) (Set.Iic a) +
            (ξ.restrict (Set.Ioi r)) (Set.Ioi a) := add_comm _ _
        _ = _ := hsum
        _ = _ := add_comm _ _
    have hfin : (ξ.restrict (Set.Ioi r)) (Set.Ioi a) ≠ ∞ := by
      rw [← hupper]
      exact measure_ne_top _ _
    exact (ENNReal.add_right_inj hfin).mp hsum'
  have hunion : (⋃ n : ℕ, Set.Ioi (1 / ((n + 1 : ℕ) : ℝ))) = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩
      exact (by positivity : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ)).trans hn
    · intro hy
      obtain ⟨m, hmpos, hm⟩ := Real.exists_nat_pos_inv_lt hy
      refine ⟨m, ?_⟩
      have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
      have hle : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / (m : ℝ) := by
        apply one_div_le_one_div_of_le hmR
        norm_num
      exact hle.trans_lt (by simpa [one_div] using hm)
  rw [← hunion]
  apply (Measure.restrict_iUnion_congr (μ := ν) (ν := ξ)
    (s := fun n : ℕ => Set.Ioi (1 / ((n + 1 : ℕ) : ℝ)))).2
  intro n
  apply hrestrict
  positivity
theorem solution
    (Pi : Measure ℝ) (α : ℝ) (hα : 0 < α)
    (hFinite : ∀ v : ℝ, 0 < v → Pi (Ioi v) < ⊤)
    (hPositive : 0 < Pi (Ioi 0))
    (hScale : ∀ r : ℝ, 0 < r →
      Measure.map (fun z : ℝ => r*z) Pi = ENNReal.ofReal (r^α) • Pi) :
    ∃ C : ℝ, 0 < C ∧ Pi.restrict (Ioi 0) =
      (volume.restrict (Ioi (0:ℝ))).withDensity (fun z : ℝ =>
        ENNReal.ofReal (C*z^(-α-1))) := by
  let A := (Pi (Ioi 1)).toReal
  let f (z : ℝ) := ENNReal.ofReal ((A*α)*z^(-α-1))
  let M := (volume.restrict (Ioi (0:ℝ))).withDensity f
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hA1 : ENNReal.ofReal A = Pi (Ioi 1) := ENNReal.ofReal_toReal (hFinite 1 zero_lt_one).ne
  have hm (v : ℝ) (hv : 0 < v) : M (Ioi v) = ENNReal.ofReal (A*v^(-α)) := by
    unfold M
    rw [withDensity_apply _ measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      Ioi_inter_Ioi,max_eq_left hv.le]
    exact stablePositivePowerDensityHasPowerTailsV1 α A v hα hA hv
  have hTail (v : ℝ) (hv : 0 < v) : Pi (Ioi v) = M (Ioi v) := by
    rw [dilationHomogeneityGivesPositiveTailPowerV1 Pi α hScale v hv,hm v hv,← hA1,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hv.le _),mul_comm]
  have hM : M.restrict (Ioi 0) = M := by
    ext B hB
    rw [Measure.restrict_apply hB]
    unfold M
    rw [withDensity_apply _ (hB.inter measurableSet_Ioi),withDensity_apply _ hB]
    rw [Measure.restrict_restrict (hB.inter measurableSet_Ioi),Measure.restrict_restrict hB,inter_assoc,inter_self]
  have hEq : Pi.restrict (Ioi 0) = M :=
    (positiveMeasureRestrictionDeterminedByStrictTailsV1 hFinite hTail).trans hM
  have ha : 0 < A := by
    by_contra! h
    have he : A = 0 := le_antisymm h hA
    have hd : M univ = 0 := by
      unfold M
      rw [withDensity_apply _ MeasurableSet.univ]
      simp [f,he]
    have hz : Pi (Ioi 0) = 0 := by
      rw [← Measure.restrict_apply_univ, hEq,hd]
    exact hPositive.ne' hz
  exact ⟨A*α,mul_pos ha hα,hEq⟩
