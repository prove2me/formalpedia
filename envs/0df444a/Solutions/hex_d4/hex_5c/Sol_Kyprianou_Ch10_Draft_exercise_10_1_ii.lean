-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_1_ii
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T18:15:57.084282+00:00
-- url     : https://prove2.me/submissions/4dc3b689-0ecb-4f82-b5f0-54f86a2470dd

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_47.hex_ef.Thm_Kyprianou_Ch10_Grey_compound_jump_kernel_at_infinity
import Theorems.hex_7b.hex_df.Thm_Kyprianou_Ch10_Grey_compound_cumulant_remainder_at_infinity
import Theorems.hex_fe.hex_95.Thm_Kyprianou_Ch10_Grey_compound_transition_floor_and_atom
import Theorems.hex_a5.hex_60.Thm_Kyprianou_Ch10_Grey_compound_scaled_population_change_bound
import Theorems.hex_e4.hex_51.Thm_Kyprianou_Ch10_Grey_integer_stabilization_from_small_changes
import Theorems.hex_1a.hex_17.Thm_Kyprianou_Ch10_Grey_right_continuous_stabilization_witness
import Theorems.hex_a9.hex_b0.Thm_Kyprianou_Ch10_Grey_no_zero_under_linear_mechanism_ceiling
import Theorems.hex_2a.hex_ff.Thm_Kyprianou_Ch10_Grey_nonnegative_right_slope_is_finite
import Theorems.hex_8e.hex_83.Thm_Kyprianou_Ch10_Grey_actual_population_first_moment
import Theorems.hex_12.hex_fd.Thm_Kyprianou_Ch10_Grey_conservative_of_finite_right_slope
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution : Kyprianou.Ch10.StageD1Certificates.certExercise10_1_ii := by
  intro Ω m Y T c rate F hB hM hCd hY hc hrate hF hF0 hSub hψ x hx
  letI := hF
  letI := Y.probability x
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have hrR : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hk : T.killing = 0 := by
    have H := hψ 0
    simp [Mechanism.psi,Mechanism.jumpIntegrand] at H
    exact_mod_cast H
  obtain ⟨p,hp,hp0⟩ := hSub
  obtain ⟨ρ,hρ0,hρp,_⟩ := nonnegative_right_slope_is_finite T hk p hp hp0.le
  have hρ : 0 < ρ := by rw [← hρp] at hp0; exact_mod_cast hp0
  have hSlope : HasRightSlope (Mechanism.psi T) (ρ : EReal) := hρp ▸ hp
  obtain ⟨u,hu,hLap⟩ := hY
  let ℓ := fun q : ℝ => ∫ z : Time, (1-Real.exp (-(q*(z : ℝ)))) ∂F
  have hψR (q : ℝ) (hq : 0 ≤ q) : Mechanism.psi T q.toNNReal = (c : ℝ)*q-(rate : ℝ)*ℓ q := by
    simpa [ℓ,Real.coe_toNNReal _ hq] using hψ q.toNNReal
  have hBounds (q : ℝ) (hq : 0 ≤ q) : 0 ≤ ℓ q ∧ ℓ q ≤ 1 := by
    have hN (z : Time) : 0 ≤ 1-Real.exp (-(q*(z : ℝ))) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq z.coe_nonneg)))
    have hU (z : Time) : 1-Real.exp (-(q*(z : ℝ))) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
    refine ⟨integral_nonneg hN,?_⟩
    have hI : Integrable (fun z : Time => 1-Real.exp (-(q*(z : ℝ)))) F := by
      refine (integrable_const (1 : ℝ)).mono' ?_ ?_
      · exact (show Measurable (fun z : Time => 1-Real.exp (-(q*(z : ℝ)))) by fun_prop).aestronglyMeasurable
      · exact Eventually.of_forall fun z => by simp [Real.norm_eq_abs,abs_of_nonneg (hN z),hU z]
    simpa [ℓ] using integral_mono hI (integrable_const (1 : ℝ)) hU
  have hC : ContinuousOn ℓ (Ici 0) := by
    have hPsi := (branching_psi_continuous_convex T).2.1.comp continuous_real_toNNReal
    have H : Continuous (fun q : ℝ => ((c : ℝ)*q-Mechanism.psi T q.toNNReal)/(rate : ℝ)) :=
      ((continuous_const.mul continuous_id).sub hPsi).div_const _
    apply H.continuousOn.congr
    intro q hq
    change ℓ q = ((c : ℝ)*q-Mechanism.psi T q.toNNReal)/(rate : ℝ)
    rw [hψR q hq]
    field_simp [hrR.ne']
    <;> ring
  have hK := compound_jump_kernel_at_infinity F hF0
  let K (t : Time) := (rate : ℝ)/(c : ℝ)*(1-Real.exp (-(c : ℝ)*(t : ℝ)))
  let S (t : Time) := ENNReal.ofReal (Real.exp ((c : ℝ)*(t : ℝ)))
  let Z (t : Time) w := S t * Y.process t w
  have hK0 (t : Time) : 0 ≤ K t :=
    mul_nonneg (div_nonneg hrR.le hcR.le)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hcR.le t.coe_nonneg))))
  have hK1 (t : Time) : K t ≤ (rate : ℝ)/(c : ℝ) :=
    mul_le_of_le_one_right (div_nonneg hrR.le hcR.le) (sub_le_self _ (Real.exp_pos _).le)
  have hAt (t z : Time) := compound_transition_floor_and_atom Y t (u t) c (K t)
    (hLap · t ·)
    (compound_cumulant_remainder_at_infinity T u hu c rate hcR hrR.le ℓ hC hBounds hK hψR t t.coe_nonneg).1
    (compound_cumulant_remainder_at_infinity T u hu c rate hcR hrR.le ℓ hC hBounds hK hψR t t.coe_nonneg).2 z
  have hM1 (s : Time) := actual_population_first_moment Y T ⟨u,hu,hLap⟩ hk ρ hSlope hρ.le x s hx
  have hCB (s t : Time) := compound_scaled_population_change_bound Y hB hM c (K t) (hK0 t) x s t
    (fun z => by simpa only [neg_mul] using hAt t z) (hM1 s).1
  have hMono (s t : Time) (hst : s ≤ t) : ∀ᵐ w ∂Y.law x, Z s w ≤ Z t w := by
    simpa [Z,S,add_tsub_cancel_of_le hst] using (hCB s (t-s)).1
  let e (n : ℕ) := ENNReal.ofReal (((rate : ℝ)/(c : ℝ)) * ((x : ℝ)*Real.exp (-ρ*(n : ℝ))))
  have hE : Tendsto e atTop (nhds 0) := by
    have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have H := Real.tendsto_exp_atBot.comp (hCast.atTop_mul_const_of_neg (neg_lt_zero.mpr hρ))
    simpa [e,Function.comp_def,mul_comm,neg_mul] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((H.const_mul (x : ℝ)).const_mul ((rate : ℝ)/(c : ℝ)))
  have hDiff (n j : ℕ) (hnj : n ≤ j) : Y.law x {w | Z n w ≠ Z j w} ≤ e n := by
    have H := (hCB (n : Time) ((j : Time)-(n : Time))).2
    rw [add_tsub_cancel_of_le (Nat.cast_le.mpr hnj),(hM1 (n : Time)).2] at H
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (hK1 _) (mul_nonneg x.coe_nonneg (Real.exp_pos _).le)
  have hMn : ∀ᵐ w ∂Y.law x, Monotone (fun n : ℕ => Z n w) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun j => ?_
    by_cases h : n ≤ j
    · exact (hMono _ _ (Nat.cast_le.mpr h)).mono fun _ H _ => H
    · exact Eventually.of_forall fun _ H => False.elim (h H)
  have hInt := integer_stabilization_from_small_changes (Y.law x) (fun n w => Z n w) hMn e hE hDiff
  have hS (t : Time) : S t ≠ 0 ∧ S t ≠ ⊤ :=
    ⟨(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne',ENNReal.ofReal_ne_top⟩
  have hZ (t : Time) : Measurable (Z t) := measurable_const.mul (Y.measurable_coordinate t)
  have hRc : ∀ᵐ w ∂Y.law x, ∀ t : Time,
      Tendsto (fun s => Z s w) (nhdsWithin t (Ici t)) (nhds (Z t w)) := by
    filter_upwards [hCd x] with w hw
    intro t
    have hCont : Continuous S := ENNReal.continuous_ofReal.comp (by fun_prop)
    exact ENNReal.Tendsto.mul (hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Or.inl (hS t).1) (hw.1 t) (Or.inr (hS t).2)
  have hPF (n : ℕ) : ∀ᵐ w ∂Y.law x, 0 < Z n w ∧ Z n w < ⊤ := by
    have hP := no_zero_under_linear_mechanism_ceiling Y T hM hCd ⟨u,hu,hLap⟩ c
      (fun q => by
        have H := hψR q q.coe_nonneg
        rw [Real.toNNReal_coe] at H
        rw [H]
        exact sub_le_self _ (mul_nonneg hrR.le (hBounds q q.coe_nonneg).1))
      x hx
    have hAtP : ∀ᵐ w ∂Y.law x, 0 < Y.process n w := by
      apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const (Y.measurable_coordinate _))).mpr
      apply le_antisymm prob_le_one
      rw [← hP]
      exact measure_mono fun _ h => h (n : Time)
    have hFin := (mem_ae_iff_prob_eq_one (measurableSet_eq_fun (Y.measurable_coordinate _) measurable_const).compl).mpr
      (conservative_of_finite_right_slope Y T ⟨u,hu,hLap⟩ hk ρ hSlope x n)
    filter_upwards [hAtP,hFin] with w hw hf
    exact ⟨pos_iff_ne_zero.mpr (mul_ne_zero (hS n).1 hw.ne'),ENNReal.mul_lt_top (hS n).2.lt_top (lt_top_iff_ne_top.mpr hf)⟩
  obtain ⟨amp,stop,hamp,hstop,hEq⟩ := right_continuous_stabilization_witness (Y.law x) Z hZ hMono hRc hPF hInt
  refine ⟨amp,stop,hamp,hstop,?_⟩
  apply le_antisymm prob_le_one
  rw [← hEq]
  apply measure_mono
  intro w hw
  refine ⟨hw.1,hw.2.1,hw.2.2.1,fun t ht => ?_⟩
  have H := hw.2.2.2 t ht
  change S t * Y.process t w = amp w at H
  have he : ENNReal.ofReal (Real.exp (-((c : ℝ)*(t : ℝ)))) * S t = 1 := by
    unfold S
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    simp
  rw [← H,← mul_assoc,he,one_mul]
