-- Prove2me | solution 1 for MFIrrev.Equilibrium.ratio_moment_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T13:00:39.886856+00:00
-- url     : https://prove2.me/submissions/4cec4f42-74b1-40bf-9a5e-2335171ee01f

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_33.hex_b9.Thm_MFIrrev_Equilibrium_ito_exp_martingale
import Theorems.hex_4d.hex_03.Thm_MFIrrev_Equilibrium_exp_mart_lintegral
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevOS
open MFIrrev.Equilibrium

/-- right grid point `(k+1)/(n+1)` -/
noncomputable def kk (n k : ℕ) : ℝ≥0 := Real.toNNReal (((k : ℝ) + 1) / ((n : ℝ) + 1))

/-- grid index of `t` -/
noncomputable def fl (n : ℕ) (t : ℝ) : ℕ := ⌊((n : ℝ) + 1) * t⌋₊

lemma kk_fl_bounds (n : ℕ) (t : ℝ) :
    ((t.toNNReal : ℝ≥0) : ℝ) < kk n (fl n t) ∧
      (kk n (fl n t) : ℝ) ≤ (t.toNNReal : ℝ) + 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfl : fl n t = ⌊((n : ℝ) + 1) * (t.toNNReal : ℝ)⌋₊ := by
    unfold fl
    rcases le_or_gt 0 t with ht | ht
    · rw [Real.coe_toNNReal _ ht]
    · rw [Real.toNNReal_of_nonpos ht.le, NNReal.coe_zero, mul_zero, Nat.floor_zero]
      exact Nat.floor_of_nonpos (by nlinarith)
  set u : ℝ := (t.toNNReal : ℝ) with hu
  have hu0 : 0 ≤ u := NNReal.coe_nonneg _
  have hpos : 0 ≤ (((fl n t : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) := by positivity
  unfold kk
  rw [Real.coe_toNNReal _ hpos, hfl]
  have h1 := Nat.lt_floor_add_one (((n : ℝ) + 1) * u)
  have h2 := Nat.floor_le (mul_nonneg hn.le hu0)
  constructor
  · rw [lt_div_iff₀ hn]; linarith
  · rw [div_le_iff₀ hn]
    have : (u + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * u + 1 := by
      field_simp
    rw [this]; linarith

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma eps_eventually (S : Setting Ω)
    (hR : ∀ (ω : Ω) (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → S.ε s ω = S.ε t ω)
    (t : ℝ) (ω : Ω) :
    ∀ᶠ n : ℕ in atTop, S.ε (kk n (fl n t)) ω = S.ε t.toNNReal ω := by
  obtain ⟨h, hh, hc⟩ := hR ω t.toNNReal
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < h from hh)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨b1, b2⟩ := kk_fl_bounds n t
  apply hc
  · exact le_of_lt (by exact_mod_cast b1)
  · have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have : (kk n (fl n t) : ℝ) < (t.toNNReal : ℝ) + (h : ℝ) := by linarith
    exact_mod_cast this

lemma epsG_meas (S : Setting Ω) (hA : ∀ t, Measurable[S.ℱ t] (S.ε t))
    (hR : ∀ (ω : Ω) (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → S.ε s ω = S.ε t ω)
    (g : Fin 2 → ℝ) : Measurable (fun p : ℝ × Ω => g (S.ε p.1.toNNReal p.2)) := by
  have hmeas : ∀ n : ℕ, Measurable (fun p : ℝ × Ω => g (S.ε (kk n (fl n p.1)) p.2)) := by
    intro n
    have h1 : Measurable (fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2)) := by
      refine measurable_from_prod_countable_right
        (f := fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2)) (fun k => ?_)
      have hk : Measurable (S.ε (kk n k)) := (hA (kk n k)).mono (S.ℱ.le (kk n k)) le_rfl
      exact (measurable_of_countable g).comp hk
    have h2 : Measurable (fun p : ℝ × Ω => (fl n p.1, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      unfold fl
      exact Nat.measurable_floor.comp ((measurable_const.mul measurable_id).comp measurable_fst)
    exact Measurable.comp (g := fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2))
      (f := fun p : ℝ × Ω => (fl n p.1, p.2)) h1 h2
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]
  intro p
  apply tendsto_const_nhds.congr'
  filter_upwards [eps_eventually S hR p.1 p.2] with n hn
  simp [hn]

lemma intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) (by simp) hf.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x

lemma M_meas (m : Params) (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S) (t : ℝ≥0) :
    Measurable (S.M t) := by
  obtain ⟨hP, hcomp, hB, hchain, -, -, -, hito, -, -⟩ := hS
  have := hcomp
  obtain ⟨a, ha, -, -, hJ⟩ := hito.2 t
  have : AEMeasurable (S.M t) P := by
    refine hJ.aemeasurable (fun n => ?_)
    unfold EthierKurtz.itoStepSum
    refine Finset.aemeasurable_fun_sum _ (fun k hk => ?_)
    have hk' : k < 2 ^ n := Finset.mem_range.1 hk
    exact ((ha n k hk').mono (S.ℱ.le _) le_rfl).aemeasurable.mul
      ((hB.toIsPreBrownianReal.aemeasurable _).sub (hB.toIsPreBrownianReal.aemeasurable _))
  exact aemeasurable_iff_measurable.1 this


section Part2
variable (m : Params) (P : Measure Ω) (S : Setting Ω)

/-- bundled regularity facts extracted from `IsSetting` -/
structure Reg : Prop where
  adapt : ∀ t, Measurable[S.ℱ t] (S.ε t)
  rc : ∀ (ω : Ω) (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → S.ε s ω = S.ε t ω
  Mmeas : ∀ t, Measurable (S.M t)
  Mcont : ∀ ω, Continuous fun t => S.M t ω

lemma reg_of (hS : IsSetting m P S) : Reg S :=
  ⟨hS.2.2.2.1.1, hS.2.2.2.1.2.1, M_meas m P S hS, hS.2.2.2.2.2.2.2.2.1⟩

variable {S}

lemma epsG_path (hR : Reg S) (g : Fin 2 → ℝ) (ω : Ω) :
    Measurable (fun t : ℝ => g (S.ε t.toNNReal ω)) :=
  (epsG_meas S hR.adapt hR.rc g).comp (measurable_id.prodMk measurable_const)

lemma epsG_bdd (g : Fin 2 → ℝ) (j : Fin 2) : |g j| ≤ |g 0| + |g 1| := by
  fin_cases j <;> simp [abs_nonneg]

lemma sigSq_ii (hR : Reg S) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => m.σ (S.ε s.toNNReal ω) ^ 2) volume a b :=
  intervalIntegrable_of_bdd (epsG_path hR (fun j => m.σ j ^ 2) ω) _
    (fun x => epsG_bdd (fun j => m.σ j ^ 2) _) a b

lemma sigSqInt_cont (hR : Reg S) (ω : Ω) : Continuous fun t : ℝ≥0 => sigSqInt m S t ω := by
  unfold sigSqInt
  exact (intervalIntegral.continuous_primitive (sigSq_ii m hR ω) 0).comp NNReal.continuous_coe

lemma sigSqInt_meas (hR : Reg S) (t : ℝ≥0) : Measurable fun ω => sigSqInt m S t ω := by
  unfold sigSqInt
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  have hsm : StronglyMeasurable (Function.uncurry fun (ω : Ω) (s : ℝ) => m.σ (S.ε s.toNNReal ω) ^ 2) :=
    ((epsG_meas S hR.adapt hR.rc (fun j => m.σ j ^ 2)).comp measurable_swap).stronglyMeasurable
  exact (hsm.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) t))).measurable


end Part2

lemma kk_tendsto (t : ℝ) :
    Tendsto (fun n => kk n (fl n t)) atTop (𝓝[≥] t.toNNReal) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun n => le_of_lt (by exact_mod_cast (kk_fl_bounds n t).1)⟩
  rw [← NNReal.tendsto_coe]
  have h0 : Tendsto (fun n : ℕ => (t.toNNReal : ℝ) + 1 / ((n : ℝ) + 1)) atTop
      (𝓝 ((t.toNNReal : ℝ) + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun n => le_of_lt (kk_fl_bounds n t).1) (fun n => (kk_fl_bounds n t).2)

/-- A right-continuous process with measurable sections is jointly measurable. -/
lemma ctrl_meas (K : ℝ≥0 → Ω → ℝ) (hK : ∀ t, Measurable (K t))
    (hrc : ∀ ω t, ContinuousWithinAt (fun s => K s ω) (Ici t) t) :
    Measurable (fun p : ℝ × Ω => K p.1.toNNReal p.2) := by
  have hmeas : ∀ n : ℕ, Measurable (fun p : ℝ × Ω => K (kk n (fl n p.1)) p.2) := by
    intro n
    have h1 : Measurable (fun q : ℕ × Ω => K (kk n q.1) q.2) :=
      measurable_from_prod_countable_right (f := fun q : ℕ × Ω => K (kk n q.1) q.2)
        (fun k => hK (kk n k))
    have h2 : Measurable (fun p : ℝ × Ω => (fl n p.1, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      unfold fl
      exact Nat.measurable_floor.comp ((measurable_const.mul measurable_id).comp measurable_fst)
    exact Measurable.comp (g := fun q : ℕ × Ω => K (kk n q.1) q.2)
      (f := fun p : ℝ × Ω => (fl n p.1, p.2)) h1 h2
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]
  intro p
  exact (hrc p.2 p.1.toNNReal).tendsto.comp (kk_tendsto p.1)

section Main
variable (m : Params) {S : Setting Ω}

lemma Y_cont (hR : Reg S) (x : ℝ) (ω : Ω) : Continuous fun t : ℝ≥0 => Y m S x t ω := by
  unfold Y
  have := sigSqInt_cont m hR ω
  have := hR.Mcont ω
  fun_prop

lemma Y_meas (hR : Reg S) (x : ℝ) : Measurable fun p : ℝ≥0 × Ω => Y m S x p.1 p.2 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t ω => Y m S x t ω)
    (Y_cont m hR x) (fun t => by
      unfold Y
      have := sigSqInt_meas m hR t
      have := hR.Mmeas t
      fun_prop)

lemma Y_pos (x : ℝ) (hx : 0 < x) (t : ℝ≥0) (ω : Ω) : 0 < Y m S x t ω := by
  unfold Y; positivity

lemma X_eq (x : ℝ) (I : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    X m S x I t ω = Y m S x t ω * Real.exp (I t ω) := by
  unfold X Y; rw [mul_assoc, ← Real.exp_add]

end Main

section Growth
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma pcond_prob (hS : IsSetting m P S) (i : Fin 2) : IsProbabilityMeasure (Pcond P S i) := by
  haveI := hS.1
  exact cond_isProbabilityMeasure (hS.2.2.2.2.1 i).ne'

lemma Xbar_cont (hR : Reg S) (x : ℝ) (ω : Ω) : Continuous fun t : ℝ≥0 => Xbar m S x t ω := by
  unfold Xbar
  have := sigSqInt_cont m hR ω
  have := hR.Mcont ω
  fun_prop

lemma Xbar_meas (hR : Reg S) (x : ℝ) : Measurable fun p : ℝ≥0 × Ω => Xbar m S x p.1 p.2 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t ω => Xbar m S x t ω)
    (Xbar_cont m hR x) (fun t => by
      unfold Xbar
      have := sigSqInt_meas m hR t
      have := hR.Mmeas t
      fun_prop)

noncomputable def smax : ℝ := max (m.σ 0 ^ 2) (m.σ 1 ^ 2)

lemma sig_le (j : Fin 2) : m.σ j ^ 2 ≤ smax m := by
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma sigSqInt_le (hR : Reg S) (t : ℝ≥0) (ω : Ω) : sigSqInt m S t ω ≤ smax m * t := by
  unfold sigSqInt
  have h := intervalIntegral.integral_mono_on (NNReal.coe_nonneg t) (sigSq_ii m hR ω 0 t)
    (intervalIntegrable_const (c := smax m)) (fun s _ => sig_le m _)
  simpa [mul_comm] using h

lemma Xbar_split (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    Xbar m S x t ω = x * Real.exp (S.M t ω - sigSqInt m S t ω / 2)
      * Real.exp (-(m.δ * t) + sigSqInt m S t ω) := by
  unfold Xbar
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring


end Growth

section WIN
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma smax_nonneg (m : Params) : 0 ≤ smax m := le_trans (sq_nonneg _) (sig_le m 0)

lemma sig_incr (m : Params) {S : Setting Ω} (hR : Reg S) (ω : Ω) {s t : ℝ≥0} (hst : s ≤ t) :
    0 ≤ sigSqInt m S t ω - sigSqInt m S s ω ∧
      sigSqInt m S t ω - sigSqInt m S s ω ≤ smax m * ((t : ℝ) - s) := by
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have e : sigSqInt m S t ω - sigSqInt m S s ω =
      ∫ r in (s : ℝ)..(t : ℝ), m.σ (S.ε r.toNNReal ω) ^ 2 := by
    unfold sigSqInt
    exact intervalIntegral.integral_interval_sub_left (sigSq_ii m hR ω _ _) (sigSq_ii m hR ω _ _)
  rw [e]
  refine ⟨intervalIntegral.integral_nonneg hst' (fun r _ => sq_nonneg _), ?_⟩
  have h := intervalIntegral.integral_mono_on hst' (sigSq_ii m hR ω s t)
    (intervalIntegrable_const (c := smax m)) (fun r _ => sig_le m _)
  simpa [mul_comm] using h


lemma M_adapt (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S) (t : ℝ≥0) :
    Measurable[S.ℱ t] (S.M t) := by
  have h1 := ((ito_exp_martingale m P S hS 1).1 t).measurable
  have h2 := ((ito_exp_martingale m P S hS 2).1 t).measurable
  have e : S.M t = fun ω => 2 * Real.log (Real.exp (1 * S.M t ω - 1 ^ 2 / 2 * sigSqInt m S t ω)) -
      Real.log (Real.exp (2 * S.M t ω - 2 ^ 2 / 2 * sigSqInt m S t ω)) / 2 := by
    funext ω; rw [Real.log_exp, Real.log_exp]; ring
  rw [e]
  exact (h1.log.const_mul 2).sub (h2.log.div_const 2)


lemma rexp_taylor (y : ℝ) (n : ℕ) :
    |Real.exp y - ∑ k ∈ Finset.range n, y ^ k / (k.factorial : ℝ)| ≤ |y| ^ n * Real.exp |y| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (y : ℂ) n
  have e1 : Complex.exp (y : ℂ) - ∑ k ∈ Finset.range n, (y : ℂ) ^ k / (k.factorial : ℂ) =
      ((Real.exp y - ∑ k ∈ Finset.range n, y ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_exp]; rfl
  rw [e1, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

lemma R1_bd (y : ℝ) : |Real.exp y - 1 - y| ≤ y ^ 2 * Real.exp |y| := by
  have h := rexp_taylor y 2
  simp [Finset.sum_range_succ] at h
  rw [show Real.exp y - 1 - y = Real.exp y - (1 + y) by ring]; simpa [sq_abs] using h

lemma R2_bd (y : ℝ) : |Real.exp y - 1 - y - y ^ 2 / 2| ≤ |y| ^ 3 * Real.exp |y| := by
  have h := rexp_taylor y 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  rw [show Real.exp y - 1 - y - y ^ 2 / 2 = Real.exp y - (1 + y + y ^ 2 / 2) by ring]; exact h

lemma exp2_abs (d : ℝ) : Real.exp (2 * |d|) ≤ Real.exp (2 * d) + Real.exp (-2 * d) := by
  rcases abs_choice d with h | h <;> rw [h]
  · linarith [Real.exp_pos (-2 * d)]
  · rw [show 2 * -d = -2 * d by ring]; linarith [Real.exp_pos (2 * d)]

lemma z_exp_bd (d a A0 : ℝ) (ha0 : 0 ≤ a) (haA : a ≤ A0) (k : ℕ) :
    (|d| + a) ^ k * Real.exp (|d| + a) ≤
      (k.factorial : ℝ) * Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d)) := by
  have hz : 0 ≤ |d| + a := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hz k
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h2 : (|d| + a) ^ k ≤ k.factorial * Real.exp (|d| + a) := by
    rw [div_le_iff₀ hf] at h1; linarith
  have h3 : Real.exp (|d| + a) * Real.exp (|d| + a) ≤ Real.exp (2 * A0) * Real.exp (2 * |d|) := by
    rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
  calc (|d| + a) ^ k * Real.exp (|d| + a)
      ≤ k.factorial * Real.exp (|d| + a) * Real.exp (|d| + a) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = k.factorial * (Real.exp (|d| + a) * Real.exp (|d| + a)) := by ring
    _ ≤ k.factorial * (Real.exp (2 * A0) * Real.exp (2 * |d|)) := by gcongr
    _ ≤ k.factorial * (Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d))) := by
        gcongr; exact exp2_abs d
    _ = _ := by ring

lemma y_bd (q d a : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (ha0 : 0 ≤ a) (sgn : ℝ) (hs : |sgn| = 1) :
    |sgn * q * d - q ^ 2 / 2 * a| ≤ q * (|d| + a) ∧ |sgn * q * d - q ^ 2 / 2 * a| ≤ |d| + a := by
  have e1 : |sgn * q * d| = q * |d| := by
    rw [abs_mul, abs_mul, hs, abs_of_pos hq0, one_mul]
  have e2 : |q ^ 2 / 2 * a| = q ^ 2 / 2 * a := abs_of_nonneg (mul_nonneg (by positivity) ha0)
  have h1 : |sgn * q * d - q ^ 2 / 2 * a| ≤ q * |d| + q ^ 2 / 2 * a := by
    calc |sgn * q * d - q ^ 2 / 2 * a| ≤ |sgn * q * d| + |q ^ 2 / 2 * a| := abs_sub _ _
      _ = q * |d| + q ^ 2 / 2 * a := by rw [e1, e2]
  have hqq : q ^ 2 / 2 ≤ q := by nlinarith
  have h2 : q ^ 2 / 2 * a ≤ q * a := mul_le_mul_of_nonneg_right hqq ha0
  have hqa : q * |d| ≤ |d| := by nlinarith [abs_nonneg d]
  have hqa2 : q * a ≤ a := by nlinarith
  constructor
  · linarith
  · linarith

lemma pt1 (q d a A0 : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (ha0 : 0 ≤ a) (haA : a ≤ A0) :
    |(Real.exp (q * d - q ^ 2 / 2 * a) - Real.exp ((-q) * d - (-q) ^ 2 / 2 * a)) - 2 * q * d| ≤
      4 * q ^ 2 * Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d)) := by
  have e : (Real.exp (q * d - q ^ 2 / 2 * a) - Real.exp ((-q) * d - (-q) ^ 2 / 2 * a)) - 2 * q * d =
      (Real.exp (1 * q * d - q ^ 2 / 2 * a) - 1 - (1 * q * d - q ^ 2 / 2 * a)) -
      (Real.exp ((-1) * q * d - q ^ 2 / 2 * a) - 1 - ((-1) * q * d - q ^ 2 / 2 * a)) := by
    have h1 : (-q) * d - (-q) ^ 2 / 2 * a = (-1) * q * d - q ^ 2 / 2 * a := by ring
    have h2 : q * d - q ^ 2 / 2 * a = 1 * q * d - q ^ 2 / 2 * a := by ring
    rw [h1, h2]; ring
  rw [e]
  obtain ⟨hp1, hp2⟩ := y_bd q d a hq0 hq1 ha0 1 (by simp)
  obtain ⟨hm1, hm2⟩ := y_bd q d a hq0 hq1 ha0 (-1) (by simp)
  have hz : (|d| + a) ^ 2 * Real.exp (|d| + a) ≤
      2 * Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d)) := by
    have := z_exp_bd d a A0 ha0 haA 2
    simpa [Nat.factorial] using this
  have hzz : 0 ≤ |d| + a := by positivity
  have key : ∀ y : ℝ, |y| ≤ q * (|d| + a) → |y| ≤ |d| + a →
      |Real.exp y - 1 - y| ≤ q ^ 2 * ((|d| + a) ^ 2 * Real.exp (|d| + a)) := by
    intro y h1 h2
    refine (R1_bd y).trans ?_
    have h3 : y ^ 2 ≤ (q * (|d| + a)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h4 : Real.exp |y| ≤ Real.exp (|d| + a) := Real.exp_le_exp.2 h2
    calc y ^ 2 * Real.exp |y| ≤ (q * (|d| + a)) ^ 2 * Real.exp (|d| + a) :=
          mul_le_mul h3 h4 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have k1 := key _ hp1 hp2
  have k2 := key _ hm1 hm2
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
  calc _ ≤ |Real.exp (1 * q * d - q ^ 2 / 2 * a) - 1 - (1 * q * d - q ^ 2 / 2 * a)| +
        |Real.exp ((-1) * q * d - q ^ 2 / 2 * a) - 1 - ((-1) * q * d - q ^ 2 / 2 * a)| :=
        abs_sub _ _
    _ ≤ q ^ 2 * ((|d| + a) ^ 2 * Real.exp (|d| + a)) +
        q ^ 2 * ((|d| + a) ^ 2 * Real.exp (|d| + a)) := add_le_add k1 k2
    _ ≤ q ^ 2 * (2 * Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d))) +
        q ^ 2 * (2 * Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d))) := by
        gcongr <;> exact hz
    _ = _ := by ring

lemma pt2 (q d a A0 : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (ha0 : 0 ≤ a) (haA : a ≤ A0) :
    |(Real.exp (q * d - q ^ 2 / 2 * a) + Real.exp ((-q) * d - (-q) ^ 2 / 2 * a) - 2) -
        q ^ 2 * (d ^ 2 - a)| ≤
      q ^ 3 * (A0 ^ 2 / 4 + 12 * Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d))) := by
  have e : (Real.exp (q * d - q ^ 2 / 2 * a) + Real.exp ((-q) * d - (-q) ^ 2 / 2 * a) - 2) -
        q ^ 2 * (d ^ 2 - a) = q ^ 4 * a ^ 2 / 4 +
      (Real.exp (1 * q * d - q ^ 2 / 2 * a) - 1 - (1 * q * d - q ^ 2 / 2 * a) -
        (1 * q * d - q ^ 2 / 2 * a) ^ 2 / 2) +
      (Real.exp ((-1) * q * d - q ^ 2 / 2 * a) - 1 - ((-1) * q * d - q ^ 2 / 2 * a) -
        ((-1) * q * d - q ^ 2 / 2 * a) ^ 2 / 2) := by
    have h1 : (-q) * d - (-q) ^ 2 / 2 * a = (-1) * q * d - q ^ 2 / 2 * a := by ring
    have h2 : q * d - q ^ 2 / 2 * a = 1 * q * d - q ^ 2 / 2 * a := by ring
    rw [h1, h2]; ring
  rw [e]
  obtain ⟨hp1, hp2⟩ := y_bd q d a hq0 hq1 ha0 1 (by simp)
  obtain ⟨hm1, hm2⟩ := y_bd q d a hq0 hq1 ha0 (-1) (by simp)
  have hz : (|d| + a) ^ 3 * Real.exp (|d| + a) ≤
      6 * (Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d))) := by
    have := z_exp_bd d a A0 ha0 haA 3
    have e6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [e6] at this; linarith
  have key : ∀ y : ℝ, |y| ≤ q * (|d| + a) → |y| ≤ |d| + a →
      |Real.exp y - 1 - y - y ^ 2 / 2| ≤ q ^ 3 * ((|d| + a) ^ 3 * Real.exp (|d| + a)) := by
    intro y h1 h2
    refine (R2_bd y).trans ?_
    have h3 : |y| ^ 3 ≤ (q * (|d| + a)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
    have h4 : Real.exp |y| ≤ Real.exp (|d| + a) := Real.exp_le_exp.2 h2
    calc |y| ^ 3 * Real.exp |y| ≤ (q * (|d| + a)) ^ 3 * Real.exp (|d| + a) :=
          mul_le_mul h3 h4 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have k1 := key _ hp1 hp2
  have k2 := key _ hm1 hm2
  have hq3 : q ^ 3 ≤ q ^ 3 := le_rfl
  have hq4 : q ^ 4 ≤ q ^ 3 := by
    calc q ^ 4 = q ^ 3 * q := by ring
      _ ≤ q ^ 3 * 1 := by gcongr
      _ = q ^ 3 := mul_one _
  have ha2 : a ^ 2 ≤ A0 ^ 2 := pow_le_pow_left₀ ha0 haA 2
  have hE : 0 ≤ Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d)) := by positivity
  have hzz : 0 ≤ (|d| + a) ^ 3 * Real.exp (|d| + a) := by positivity
  calc _ ≤ |q ^ 4 * a ^ 2 / 4| +
        |Real.exp (1 * q * d - q ^ 2 / 2 * a) - 1 - (1 * q * d - q ^ 2 / 2 * a) -
          (1 * q * d - q ^ 2 / 2 * a) ^ 2 / 2| +
        |Real.exp ((-1) * q * d - q ^ 2 / 2 * a) - 1 - ((-1) * q * d - q ^ 2 / 2 * a) -
          ((-1) * q * d - q ^ 2 / 2 * a) ^ 2 / 2| := abs_add_three _ _ _
    _ ≤ q ^ 4 * A0 ^ 2 / 4 + q ^ 3 * ((|d| + a) ^ 3 * Real.exp (|d| + a)) +
        q ^ 3 * ((|d| + a) ^ 3 * Real.exp (|d| + a)) := by
        gcongr
        rw [abs_of_nonneg (by positivity)]; gcongr
    _ ≤ q ^ 3 * A0 ^ 2 / 4 + q ^ 3 * (6 * (Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d)))) +
        q ^ 3 * (6 * (Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d)))) := by
        have hA : 0 ≤ A0 ^ 2 := sq_nonneg _
        gcongr
        all_goals exact mul_le_mul hq3 hz hzz (by positivity)
    _ = _ := by ring

lemma zero_of_le (x C : ℝ) (hC : 0 ≤ C) (h : ∀ q : ℝ, 0 < q → q ≤ 1 → |x| ≤ q * C) : x = 0 := by
  by_contra hx
  have hx' : 0 < |x| := abs_pos.2 hx
  have hq : 0 < min 1 (|x| / (2 * (C + 1))) := lt_min one_pos (by positivity)
  have h1 := h _ hq (min_le_left _ _)
  have h2 : min 1 (|x| / (2 * (C + 1))) * C ≤ |x| / (2 * (C + 1)) * C :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hC
  have h3 : |x| / (2 * (C + 1)) * C < |x| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  linarith

lemma exp_le_r (q x y A0 : ℝ) (hy : y ≤ A0) :
    Real.exp (q * x) ≤ Real.exp (q ^ 2 / 2 * A0) * Real.exp (q * x - q ^ 2 / 2 * y) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.2
  have : q ^ 2 / 2 * y ≤ q ^ 2 / 2 * A0 := mul_le_mul_of_nonneg_left hy (by positivity)
  linarith

lemma abs_le_E (d : ℝ) : |d| ≤ Real.exp (2 * d) + Real.exp (-2 * d) := by
  have h1 := Real.add_one_le_exp (2 * |d|)
  have h2 := exp2_abs d
  have := abs_nonneg d
  linarith

lemma sq_le_E (d : ℝ) : d ^ 2 ≤ Real.exp (2 * d) + Real.exp (-2 * d) := by
  have h1 := Real.pow_div_factorial_le_exp _ (show 0 ≤ 2 * |d| by positivity) 2
  have h2 := exp2_abs d
  have e : (2 * |d|) ^ 2 / (Nat.factorial 2 : ℝ) = 2 * d ^ 2 := by
    rw [mul_pow, sq_abs]; norm_num [Nat.factorial]; ring
  rw [e] at h1
  nlinarith [sq_nonneg d]

lemma core_generic {P : Measure Ω} (V d a : Ω → ℝ) (A0 : ℝ)
    (hVm : Measurable V) (hdm : Measurable d) (ham : Measurable a)
    (hV0 : ∀ ω, 0 ≤ V ω) (hVi : Integrable V P)
    (ha : ∀ ω, 0 ≤ a ω ∧ a ω ≤ A0)
    (hr : ∀ q : ℝ, Integrable (fun ω => V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω)) P ∧
      ∫ ω, V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) ∂P = ∫ ω, V ω ∂P) :
    Integrable (fun ω => V ω * d ω) P ∧ ∫ ω, V ω * d ω ∂P = 0 ∧
    Integrable (fun ω => V ω * (d ω ^ 2 - a ω)) P ∧ ∫ ω, V ω * (d ω ^ 2 - a ω) ∂P = 0 := by
  have hEm : Measurable fun ω => Real.exp (2 * d ω) + Real.exp (-2 * d ω) :=
    (Real.measurable_exp.comp (hdm.const_mul 2)).add (Real.measurable_exp.comp (hdm.const_mul (-2)))
  have hG : Integrable (fun ω => V ω * (Real.exp (2 * d ω) + Real.exp (-2 * d ω))) P := by
    have h2 := (hr 2).1
    have hm2 := (hr (-2)).1
    refine ((h2.add hm2).const_mul (Real.exp ((2:ℝ) ^ 2 / 2 * A0))).mono'
      (hVm.mul hEm).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have e1 := exp_le_r 2 (d ω) (a ω) A0 (ha ω).2
    have e2 := exp_le_r (-2) (d ω) (a ω) A0 (ha ω).2
    rw [neg_sq] at e2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hV0 ω) (by positivity))]
    simp only [Pi.add_apply]
    have hv := hV0 ω
    nlinarith [mul_le_mul_of_nonneg_left e1 hv, mul_le_mul_of_nonneg_left e2 hv]
  have hVd : Integrable (fun ω => V ω * d ω) P := by
    refine hG.mono' (hVm.mul hdm).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV0 ω)]
    exact mul_le_mul_of_nonneg_left (abs_le_E _) (hV0 ω)
  have hVd2 : Integrable (fun ω => V ω * (d ω ^ 2 - a ω)) P := by
    refine ((hVi.mul_const A0).add hG).mono' (hVm.mul ((hdm.pow_const 2).sub ham)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV0 ω)]
    have h1 : |d ω ^ 2 - a ω| ≤ A0 + (Real.exp (2 * d ω) + Real.exp (-2 * d ω)) := by
      rw [abs_le]; have := sq_le_E (d ω); have := (ha ω).1; have := (ha ω).2
      constructor <;> nlinarith [sq_nonneg (d ω)]
    calc V ω * |d ω ^ 2 - a ω| ≤ V ω * (A0 + (Real.exp (2 * d ω) + Real.exp (-2 * d ω))) :=
          mul_le_mul_of_nonneg_left h1 (hV0 ω)
      _ = _ := by simp only [Pi.add_apply]; ring
  set IG := ∫ ω, V ω * (Real.exp (2 * d ω) + Real.exp (-2 * d ω)) ∂P with hIG
  have hIG0 : 0 ≤ IG := integral_nonneg fun ω => mul_nonneg (hV0 ω) (by positivity)
  have hIV0 : 0 ≤ ∫ ω, V ω ∂P := integral_nonneg hV0
  refine ⟨hVd, ?_, hVd2, ?_⟩
  · apply zero_of_le _ (2 * Real.exp (2 * A0) * IG) (by positivity)
    intro q hq0 hq1
    have hp := hr q
    have hm := hr (-q)
    have hint : Integrable (fun ω => V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) -
        V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2 * q * (V ω * d ω)) P :=
      (hp.1.sub hm.1).sub (hVd.const_mul (2 * q))
    have hval : ∫ ω, (V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) -
        V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2 * q * (V ω * d ω)) ∂P =
        -(2 * q * ∫ ω, V ω * d ω ∂P) := by
      have i1 : Integrable (fun ω => V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) -
          V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω)) P := hp.1.sub hm.1
      have i2 : Integrable (fun ω => 2 * q * (V ω * d ω)) P := hVd.const_mul (2 * q)
      rw [integral_sub i1 i2, integral_sub hp.1 hm.1, hp.2, hm.2, integral_const_mul]; ring
    have hbd : ‖∫ ω, (V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) -
        V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2 * q * (V ω * d ω)) ∂P‖ ≤
        ∫ ω, 4 * q ^ 2 * Real.exp (2 * A0) * (V ω * (Real.exp (2 * d ω) + Real.exp (-2 * d ω))) ∂P := by
      refine norm_integral_le_of_norm_le (hG.const_mul _) (ae_of_all _ fun ω => ?_)
      have := pt1 q (d ω) (a ω) A0 hq0 hq1 (ha ω).1 (ha ω).2
      rw [Real.norm_eq_abs]
      calc |V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) -
            V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2 * q * (V ω * d ω)|
          = V ω * |(Real.exp (q * d ω - q ^ 2 / 2 * a ω) -
            Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω)) - 2 * q * d ω| := by
            rw [← abs_of_nonneg (hV0 ω), ← abs_mul, abs_of_nonneg (hV0 ω)]; congr 1; ring
        _ ≤ V ω * (4 * q ^ 2 * Real.exp (2 * A0) * (Real.exp (2 * d ω) + Real.exp (-2 * d ω))) :=
            mul_le_mul_of_nonneg_left this (hV0 ω)
        _ = _ := by ring
    rw [hval, integral_const_mul, norm_neg, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < 2 * q)] at hbd
    by_contra hc
    push_neg at hc
    have : 2 * q * (q * (2 * Real.exp (2 * A0) * IG)) < 2 * q * |∫ ω, V ω * d ω ∂P| :=
      mul_lt_mul_of_pos_left hc (by positivity)
    nlinarith
  · apply zero_of_le _ ((A0 ^ 2 / 4) * ∫ ω, V ω ∂P + 12 * Real.exp (2 * A0) * IG) (by positivity)
    intro q hq0 hq1
    have hp := hr q
    have hm := hr (-q)
    have hval : ∫ ω, (V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) +
        V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2 * V ω - q ^ 2 * (V ω * (d ω ^ 2 - a ω))) ∂P =
        -(q ^ 2 * ∫ ω, V ω * (d ω ^ 2 - a ω) ∂P) := by
      have i0 : Integrable (fun ω => V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) +
          V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω)) P := hp.1.add hm.1
      have i1 : Integrable (fun ω => V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) +
          V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2 * V ω) P := i0.sub (hVi.const_mul 2)
      have i2 : Integrable (fun ω => q ^ 2 * (V ω * (d ω ^ 2 - a ω))) P := hVd2.const_mul _
      have i3 : Integrable (fun ω => 2 * V ω) P := hVi.const_mul 2
      rw [integral_sub i1 i2, integral_sub i0 i3, integral_add hp.1 hm.1, hp.2, hm.2,
        integral_const_mul, integral_const_mul]; ring
    have hbd : ‖∫ ω, (V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) +
        V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2 * V ω - q ^ 2 * (V ω * (d ω ^ 2 - a ω))) ∂P‖ ≤
        ∫ ω, q ^ 3 * ((A0 ^ 2 / 4) * V ω + 12 * Real.exp (2 * A0) *
          (V ω * (Real.exp (2 * d ω) + Real.exp (-2 * d ω)))) ∂P := by
      refine norm_integral_le_of_norm_le
        (((hVi.const_mul _).add (hG.const_mul _)).const_mul _) (ae_of_all _ fun ω => ?_)
      have := pt2 q (d ω) (a ω) A0 hq0 hq1 (ha ω).1 (ha ω).2
      rw [Real.norm_eq_abs]
      calc |V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) +
            V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2 * V ω - q ^ 2 * (V ω * (d ω ^ 2 - a ω))|
          = V ω * |(Real.exp (q * d ω - q ^ 2 / 2 * a ω) +
            Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2) - q ^ 2 * (d ω ^ 2 - a ω)| := by
            rw [← abs_of_nonneg (hV0 ω), ← abs_mul, abs_of_nonneg (hV0 ω)]; congr 1; ring
        _ ≤ V ω * (q ^ 3 * (A0 ^ 2 / 4 + 12 * Real.exp (2 * A0) *
              (Real.exp (2 * d ω) + Real.exp (-2 * d ω)))) :=
            mul_le_mul_of_nonneg_left this (hV0 ω)
        _ = _ := by ring
    rw [hval, integral_const_mul, integral_add (hVi.const_mul _) (hG.const_mul _), integral_const_mul,
      integral_const_mul, norm_neg, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < q ^ 2)] at hbd
    by_contra hc
    push_neg at hc
    have : q ^ 2 * (q * ((A0 ^ 2 / 4) * ∫ ω, V ω ∂P + 12 * Real.exp (2 * A0) * IG)) <
        q ^ 2 * |∫ ω, V ω * (d ω ^ 2 - a ω) ∂P| :=
      mul_lt_mul_of_pos_left hc (by positivity)
    nlinarith

lemma ratio_lint (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S) (q : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (U : Ω → ℝ≥0∞) (hU : Measurable[S.ℱ s] U) :
    ∫⁻ ω, U ω * ENNReal.ofReal (Real.exp (q * (S.M t ω - S.M s ω) -
      q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω))) ∂P = ∫⁻ ω, U ω ∂P := by
  have hEs : Measurable[S.ℱ s] (fun ω => Real.exp (q * S.M s ω - q ^ 2 / 2 * sigSqInt m S s ω)) :=
    ((ito_exp_martingale m P S hS q).1 s).measurable
  have key := exp_mart_lintegral m P S hS q hst
    (fun ω => U ω * ENNReal.ofReal (1 / Real.exp (q * S.M s ω - q ^ 2 / 2 * sigSqInt m S s ω)))
    (hU.mul (ENNReal.measurable_ofReal.comp (hEs.const_div 1)))
  calc ∫⁻ ω, U ω * ENNReal.ofReal (Real.exp (q * (S.M t ω - S.M s ω) -
        q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω))) ∂P
      = ∫⁻ ω, U ω * ENNReal.ofReal (1 / Real.exp (q * S.M s ω - q ^ 2 / 2 * sigSqInt m S s ω)) *
          ENNReal.ofReal (Real.exp (q * S.M t ω - q ^ 2 / 2 * sigSqInt m S t ω)) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [one_div, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    _ = ∫⁻ ω, U ω * ENNReal.ofReal (1 / Real.exp (q * S.M s ω - q ^ 2 / 2 * sigSqInt m S s ω)) *
          ENNReal.ofReal (Real.exp (q * S.M s ω - q ^ 2 / 2 * sigSqInt m S s ω)) ∂P := key
    _ = ∫⁻ ω, U ω ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div,
          inv_mul_cancel₀ (Real.exp_pos _).ne', ENNReal.ofReal_one, mul_one]

lemma ratio_int (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S) (q : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (V : Ω → ℝ) (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω)
    (hVi : Integrable V P) :
    Integrable (fun ω => V ω * Real.exp (q * (S.M t ω - S.M s ω) -
      q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω))) P ∧
    ∫ ω, V ω * Real.exp (q * (S.M t ω - S.M s ω) -
      q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω)) ∂P = ∫ ω, V ω ∂P := by
  have hR := reg_of m P S hS
  have hl := ratio_lint m hS q hst (fun ω => ENNReal.ofReal (V ω)) (ENNReal.measurable_ofReal.comp hVm)
  have hVm' : Measurable V := hVm.mono (S.ℱ.le s) le_rfl
  have hmeas : Measurable (fun ω => V ω * Real.exp (q * (S.M t ω - S.M s ω) -
      q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω))) :=
    hVm'.mul (Real.measurable_exp.comp ((((hR.Mmeas t).sub (hR.Mmeas s)).const_mul q).sub
      (((sigSqInt_meas m hR t).sub (sigSqInt_meas m hR s)).const_mul _)))
  have hfin : ∫⁻ ω, ENNReal.ofReal (V ω * Real.exp (q * (S.M t ω - S.M s ω) -
      q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω))) ∂P = ∫⁻ ω, ENNReal.ofReal (V ω) ∂P := by
    simp_rw [ENNReal.ofReal_mul (hV0 _)]; exact hl
  have hnn : 0 ≤ᵐ[P] (fun ω => V ω * Real.exp (q * (S.M t ω - S.M s ω) -
      q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω))) :=
    ae_of_all _ fun ω => mul_nonneg (hV0 ω) (Real.exp_pos _).le
  have hVfin : ∫⁻ ω, ENNReal.ofReal (V ω) ∂P < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hV0)).1 hVi.2
  refine ⟨⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 (hfin ▸ hVfin)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hV0) hVi.1, hfin]

lemma core_pos (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S)
    {s t : ℝ≥0} (hst : s ≤ t) (V : Ω → ℝ) (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω)
    (hVi : Integrable V P) :
    Integrable (fun ω => V ω * (S.M t ω - S.M s ω)) P ∧
    ∫ ω, V ω * (S.M t ω - S.M s ω) ∂P = 0 ∧
    Integrable (fun ω => V ω * ((S.M t ω - S.M s ω) ^ 2 -
      (sigSqInt m S t ω - sigSqInt m S s ω))) P ∧
    ∫ ω, V ω * ((S.M t ω - S.M s ω) ^ 2 - (sigSqInt m S t ω - sigSqInt m S s ω)) ∂P = 0 := by
  have hR := reg_of m P S hS
  exact core_generic V (fun ω => S.M t ω - S.M s ω) (fun ω => sigSqInt m S t ω - sigSqInt m S s ω)
    (smax m * ((t : ℝ) - s)) (hVm.mono (S.ℱ.le s) le_rfl) ((hR.Mmeas t).sub (hR.Mmeas s))
    ((sigSqInt_meas m hR t).sub (sigSqInt_meas m hR s)) hV0 hVi
    (fun ω => sig_incr m hR ω hst) (fun q => ratio_int m hS q hst V hVm hV0 hVi)

lemma core_signed (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S)
    {s t : ℝ≥0} (hst : s ≤ t) (V : Ω → ℝ) (hVm : Measurable[S.ℱ s] V) (hVi : Integrable V P) :
    Integrable (fun ω => V ω * (S.M t ω - S.M s ω)) P ∧
    ∫ ω, V ω * (S.M t ω - S.M s ω) ∂P = 0 := by
  have hp := core_pos m hS hst (fun ω => max (V ω) 0) (hVm.max measurable_const)
    (fun ω => le_max_right _ _) hVi.pos_part
  have hn := core_pos m hS hst (fun ω => max (-V ω) 0) (hVm.neg.max measurable_const)
    (fun ω => le_max_right _ _) hVi.neg_part
  have e : (fun ω => V ω * (S.M t ω - S.M s ω)) = fun ω =>
      max (V ω) 0 * (S.M t ω - S.M s ω) - max (-V ω) 0 * (S.M t ω - S.M s ω) := by
    funext ω
    rcases le_total 0 (V ω) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [e]
  exact ⟨hp.1.sub hn.1, by rw [integral_sub hp.1 hn.1, hp.2.1, hn.2.1, sub_zero]⟩

lemma sig_zero (m : Params) (S : Setting Ω) (ω : Ω) : sigSqInt m S 0 ω = 0 := by
  simp [sigSqInt]

lemma sig_adapt (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S) (t : ℝ≥0) :
    Measurable[S.ℱ t] (fun ω => sigSqInt m S t ω) := by
  have h1 := ((ito_exp_martingale m P S hS 1).1 t).measurable
  have e : (fun ω => sigSqInt m S t ω) = fun ω =>
      2 * (S.M t ω - Real.log (Real.exp (1 * S.M t ω - 1 ^ 2 / 2 * sigSqInt m S t ω))) := by
    funext ω; rw [Real.log_exp]; ring
  rw [e]
  exact ((M_adapt m hS t).sub h1.log).const_mul 2

theorem mq_main (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S) :
    Martingale S.M S.ℱ P ∧
      Martingale (fun t ω => S.M t ω ^ 2 - sigSqInt m S t ω) S.ℱ P := by
  haveI : IsProbabilityMeasure P := hS.1
  have hM0 : ∀ ω, S.M 0 ω = 0 := hS.2.2.2.2.2.2.2.2.2
  -- integrability of M_t and M_t² − Σ_t (take s = 0, V = 1)
  have hone : ∀ t : ℝ≥0, Integrable (S.M t) P ∧
      Integrable (fun ω => S.M t ω ^ 2 - sigSqInt m S t ω) P := by
    intro t
    have h := core_pos m hS (show (0:ℝ≥0) ≤ t from bot_le) (fun _ => (1 : ℝ)) measurable_const (fun _ => zero_le_one)
      (integrable_const _)
    refine ⟨?_, ?_⟩
    · have := h.1; simp only [hM0, sub_zero, one_mul] at this; exact this
    · have := h.2.2.1; simp only [hM0, sig_zero, sub_zero, one_mul] at this
      simpa [zero_pow two_ne_zero] using this
  have hind : ∀ {s : ℝ≥0} {A : Set Ω}, MeasurableSet[S.ℱ s] A →
      Measurable[S.ℱ s] (A.indicator fun _ => (1 : ℝ)) := fun hA => measurable_const.indicator hA
  have hindI : ∀ {s : ℝ≥0} {A : Set Ω}, MeasurableSet[S.ℱ s] A →
      Integrable (A.indicator fun _ => (1 : ℝ)) P := fun {s} {A} hA =>
    (integrable_const (1 : ℝ)).indicator (S.ℱ.le s _ hA)
  have hsetI : ∀ {s : ℝ≥0} {A : Set Ω} (f : Ω → ℝ), MeasurableSet[S.ℱ s] A →
      ∫ ω in A, f ω ∂P = ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * f ω ∂P := by
    intro s A f hA
    rw [← integral_indicator (S.ℱ.le s _ hA)]
    congr 1; funext ω
    by_cases h : ω ∈ A <;> simp [h]
  refine ⟨⟨fun t => (M_adapt m hS t).stronglyMeasurable, fun s t hst => ?_⟩,
    ⟨fun t => ((M_adapt m hS t).pow_const 2 |>.sub (sig_adapt m hS t)).stronglyMeasurable,
      fun s t hst => ?_⟩⟩
  · refine (ae_eq_condExp_of_forall_setIntegral_eq (S.ℱ.le s) (hone t).1
      (fun A _ _ => (hone s).1.integrableOn) (fun A hA _ => ?_)
      (M_adapt m hS s).stronglyMeasurable.aestronglyMeasurable).symm
    have h := core_pos m hS hst _ (hind hA) (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
      (hindI hA)
    rw [hsetI _ hA, hsetI _ hA]
    have e : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * S.M t ω ∂P =
        ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * S.M s ω ∂P +
        ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * (S.M t ω - S.M s ω) ∂P := by
      rw [← integral_add]
      · congr 1; funext ω; ring
      · exact (hone s).1.bdd_mul (c := 1) (hind hA |>.mono (S.ℱ.le s) le_rfl).aestronglyMeasurable
          (ae_of_all _ fun ω => by
            by_cases h : ω ∈ A <;> simp [h])
      · exact h.1
    rw [e, h.2.1, add_zero]
  · refine (ae_eq_condExp_of_forall_setIntegral_eq (S.ℱ.le s) (hone t).2
      (fun A _ _ => (hone s).2.integrableOn) (fun A hA _ => ?_)
      (((M_adapt m hS s).pow_const 2).sub (sig_adapt m hS s)).stronglyMeasurable.aestronglyMeasurable).symm
    have h := core_pos m hS hst _ (hind hA) (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
      (hindI hA)
    -- the cross term 1_A M_s (M_t - M_s)
    have hX := core_signed m hS hst (fun ω => A.indicator (fun _ => (1 : ℝ)) ω * S.M s ω)
      ((hind hA).mul (M_adapt m hS s))
      ((hone s).1.bdd_mul (c := 1) (hind hA |>.mono (S.ℱ.le s) le_rfl).aestronglyMeasurable
          (ae_of_all _ fun ω => by by_cases h : ω ∈ A <;> simp [h]))
    have hI0 : Integrable (fun ω => A.indicator (fun _ => (1 : ℝ)) ω *
        (S.M s ω ^ 2 - sigSqInt m S s ω)) P :=
      (hone s).2.bdd_mul (c := 1) (hind hA |>.mono (S.ℱ.le s) le_rfl).aestronglyMeasurable
          (ae_of_all _ fun ω => by by_cases h : ω ∈ A <;> simp [h])
    rw [hsetI _ hA, hsetI _ hA]
    have e : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * (S.M t ω ^ 2 - sigSqInt m S t ω) ∂P =
        ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * (S.M s ω ^ 2 - sigSqInt m S s ω) ∂P +
        (∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * ((S.M t ω - S.M s ω) ^ 2 -
          (sigSqInt m S t ω - sigSqInt m S s ω)) ∂P +
        2 * ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * S.M s ω * (S.M t ω - S.M s ω) ∂P) := by
      have i1 : Integrable (fun ω => A.indicator (fun _ => (1 : ℝ)) ω * ((S.M t ω - S.M s ω) ^ 2 -
          (sigSqInt m S t ω - sigSqInt m S s ω))) P := h.2.2.1
      have i2 : Integrable (fun ω => 2 * (A.indicator (fun _ => (1 : ℝ)) ω * S.M s ω *
          (S.M t ω - S.M s ω))) P := hX.1.const_mul 2
      have i3 : Integrable (fun ω => A.indicator (fun _ => (1 : ℝ)) ω * ((S.M t ω - S.M s ω) ^ 2 -
          (sigSqInt m S t ω - sigSqInt m S s ω)) + 2 * (A.indicator (fun _ => (1 : ℝ)) ω * S.M s ω *
          (S.M t ω - S.M s ω))) P := i1.add i2
      rw [← integral_const_mul, ← integral_add i1 i2, ← integral_add hI0 i3]
      congr 1; funext ω; ring
    rw [e, h.2.2.2, hX.2, mul_zero, add_zero, add_zero]
end WIN

section AN

lemma C2_facts {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) :
    ContDiffOn ℝ 1 (deriv f) (Ioi 0) ∧ ContinuousOn (deriv (deriv f)) (Ioi 0) ∧
    DifferentiableOn ℝ f (Ioi 0) ∧ DifferentiableOn ℝ (deriv f) (Ioi 0) := by
  have h2 : ContDiffOn ℝ 2 f (Ioi 0) := hf.mono Ioi_subset_Ici_self
  have h1 : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := h2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have h0 : ContDiffOn ℝ 0 (deriv (deriv f)) (Ioi 0) := h1.deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact ⟨h1, h0.continuousOn, h2.differentiableOn (by norm_num), h1.differentiableOn (by norm_num)⟩

lemma d2_eq {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) {y : ℝ} (hy : 0 < y) :
    iteratedDerivWithin 2 f (Ici 0) y = deriv (deriv f) y := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) (hf.contDiffAt (Ici_mem_nhds hy))
    (show y ∈ Ici (0 : ℝ) from hy.le), iteratedDeriv_eq_iterate]
  rfl

lemma d2_cont {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) :
    ContinuousOn (iteratedDerivWithin 2 f (Ici 0)) (Ici 0) :=
  hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ici 0)

lemma d2_bdd {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) (b : ℝ) :
    ∃ B, ∀ y ∈ Ioc 0 b, |deriv (deriv f) y| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn
    ((d2_cont hf).mono Icc_subset_Ici_self)
  refine ⟨B, fun y hy => ?_⟩
  have := hB y ⟨hy.1.le, hy.2⟩
  rwa [d2_eq hf hy.1, Real.norm_eq_abs] at this

lemma d2_upper {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) (A s2 : ℝ) (hs2 : 0 < s2)
    (h : ∀ y : ℝ, 0 < y → s2 * y ^ 2 * deriv (deriv f) y ≤ A * (1 + y ^ 2)) :
    ∃ B, 0 ≤ B ∧ ∀ y : ℝ, 0 < y → deriv (deriv f) y ≤ B := by
  obtain ⟨B1, hB1⟩ := d2_bdd hf 1
  refine ⟨max (max B1 0) (2 * |A| / s2), le_max_of_le_left (le_max_right _ _), fun y hy => ?_⟩
  rcases le_or_gt y 1 with hy1 | hy1
  · exact (le_abs_self _).trans ((hB1 y ⟨hy, hy1⟩).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  · have h1 := h y hy
    have hy2 : 0 < s2 * y ^ 2 := by positivity
    have h2 : deriv (deriv f) y ≤ A * (1 + y ^ 2) / (s2 * y ^ 2) := by
      rw [le_div_iff₀ hy2]; linarith
    have h3 : A * (1 + y ^ 2) / (s2 * y ^ 2) ≤ 2 * |A| / s2 := by
      rw [div_le_div_iff₀ hy2 hs2]
      have hA := le_abs_self A
      have hA0 := abs_nonneg A
      have hyy : 1 + y ^ 2 ≤ 2 * y ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hyy hA0, mul_le_mul_of_nonneg_right hA (by positivity : (0:ℝ) ≤ 1 + y ^ 2)]
    linarith [le_max_right (max B1 0) (2 * |A| / s2)]

lemma d1_lower {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) (K B : ℝ) (hB0 : 0 ≤ B)
    (hK : ∀ y : ℝ, 0 ≤ y → |f y| ≤ K * (1 + y ^ 2))
    (hB : ∀ y : ℝ, 0 < y → deriv (deriv f) y ≤ B) :
    ∀ y : ℝ, 0 < y → -(6 * K + B / 2) * (1 + y) ≤ deriv f y := by
  intro y hy
  obtain ⟨h1, -, hd0, hd1⟩ := C2_facts hf
  have hsub : Ici y ⊆ Ioi (0 : ℝ) := fun u hu => lt_of_lt_of_le hy hu
  -- step 1: f'(u) - f'(y) ≤ B (u - y) for u ≥ y
  have step1 : ∀ u, y ≤ u → deriv f u - deriv f y ≤ B * (u - y) := by
    intro u hu
    refine (convex_Ici y).image_sub_le_mul_sub_of_deriv_le
      (h1.continuousOn.mono hsub) (hd1.mono (interior_subset.trans hsub)) (fun z hz => ?_)
      y (Set.mem_Ici.2 le_rfl) u hu hu
    exact hB z (hsub (interior_subset hz))
  -- step 2: g(u) = f u - f'(y) u - B/2 (u-y)^2 is nonincreasing on [y, ∞)
  set c := deriv f y
  have hg : ∀ u ∈ Ioi y, HasDerivAt (fun u => f u - c * u - B / 2 * (u - y) ^ 2)
      (deriv f u - c - B * (u - y)) u := by
    intro u hu
    have hfu : HasDerivAt f (deriv f u) u :=
      (hd0.differentiableAt (isOpen_Ioi.mem_nhds (hsub (Set.mem_Ici.2 (le_of_lt (Set.mem_Ioi.1 hu)))))).hasDerivAt
    have := (hfu.sub ((hasDerivAt_id' u).const_mul c)).sub
      ((((hasDerivAt_id' u).sub_const y).pow 2).const_mul (B / 2))
    refine this.congr_deriv ?_
    push_cast; ring
  have hgc : ContinuousOn (fun u => f u - c * u - B / 2 * (u - y) ^ 2) (Ici y) := by
    have : ContinuousOn f (Ici y) := hd0.continuousOn.mono hsub
    exact (this.sub (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
  have step2 := (convex_Ici y).image_sub_le_mul_sub_of_deriv_le hgc
    (fun u hu => by
      rw [interior_Ici] at hu
      exact (hg u hu).differentiableAt.differentiableWithinAt)
    (C := 0) (fun u hu => by
      rw [interior_Ici] at hu
      rw [(hg u hu).deriv]
      have := step1 u (le_of_lt hu); linarith)
    y (Set.mem_Ici.2 le_rfl) (y + (1 + y)) (by simp; linarith) (by linarith)
  simp only [zero_mul] at step2
  have hK1 := hK (y + (1 + y)) (by linarith)
  have hK2 := hK y hy.le
  have hK0 : 0 ≤ K := by
    have := hK 0 le_rfl; have := abs_nonneg (f 0); nlinarith
  rw [abs_le] at hK1 hK2
  have key : -(K * (1 + (y + (1 + y)) ^ 2) + K * (1 + y ^ 2) + B / 2 * (1 + y) ^ 2) ≤ c * (1 + y) := by
    nlinarith [hK1.1, hK2.2]
  have hy1 : 0 < 1 + y := by linarith
  have hb : K * (1 + (y + (1 + y)) ^ 2) + K * (1 + y ^ 2) + B / 2 * (1 + y) ^ 2 ≤
      (6 * K + B / 2) * (1 + y) ^ 2 := by nlinarith
  by_contra hc
  push Not at hc
  have : c * (1 + y) < -(6 * K + B / 2) * (1 + y) * (1 + y) := mul_lt_mul_of_pos_right hc hy1
  nlinarith

end AN

section MO

noncomputable def dM (S : Setting Ω) (s h : ℝ≥0) (ω : Ω) : ℝ := S.M (s + h) ω - S.M s ω
noncomputable def dA (m : Params) (S : Setting Ω) (s h : ℝ≥0) (ω : Ω) : ℝ :=
  sigSqInt m S (s + h) ω - sigSqInt m S s ω
/-- `Y_{s+h} / Y_s` -/
noncomputable def Rr (m : Params) (S : Setting Ω) (s h : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-(m.δ * h) - dA m S s h ω / 2 + dM S s h ω)

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma dA_bounds (hR : Reg S) (s h : ℝ≥0) (ω : Ω) :
    0 ≤ dA m S s h ω ∧ dA m S s h ω ≤ smax m * h := by
  obtain ⟨h1, h2⟩ := sig_incr m hR ω (le_self_add : s ≤ s + h)
  refine ⟨h1, ?_⟩
  have e : ((s + h : ℝ≥0) : ℝ) - s = h := by push_cast; ring
  rw [e] at h2; exact h2

lemma dM_meas (hR : Reg S) (s h : ℝ≥0) : Measurable (dM S s h) :=
  (hR.Mmeas (s + h)).sub (hR.Mmeas s)

lemma dA_meas (hR : Reg S) (s h : ℝ≥0) : Measurable (dA m S s h) :=
  (sigSqInt_meas m hR (s + h)).sub (sigSqInt_meas m hR s)

lemma Rr_meas (hR : Reg S) (s h : ℝ≥0) : Measurable (Rr m S s h) :=
  (((measurable_const.sub ((dA_meas m hR s h).div_const 2)).add (dM_meas hR s h))).exp

lemma Rr_pos (s h : ℝ≥0) (ω : Ω) : 0 < Rr m S s h ω := Real.exp_pos _

lemma ratio_h (hS : IsSetting m P S) (q : ℝ) (s h : ℝ≥0) (V : Ω → ℝ)
    (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω) (hVi : Integrable V P) :
    Integrable (fun ω => V ω * Real.exp (q * dM S s h ω - q ^ 2 / 2 * dA m S s h ω)) P ∧
    ∫ ω, V ω * Real.exp (q * dM S s h ω - q ^ 2 / 2 * dA m S s h ω) ∂P = ∫ ω, V ω ∂P :=
  ratio_int m hS q (le_self_add : s ≤ s + h) V hVm hV0 hVi

lemma mo_R (hS : IsSetting m P S) (s h : ℝ≥0) (V : Ω → ℝ)
    (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω) (hVi : Integrable V P) :
    Integrable (fun ω => V ω * Rr m S s h ω) P ∧
    ∫ ω, V ω * Rr m S s h ω ∂P = Real.exp (-(m.δ * h)) * ∫ ω, V ω ∂P := by
  have hr := ratio_h m hS 1 s h V hVm hV0 hVi
  have e : (fun ω => V ω * Rr m S s h ω) = fun ω => Real.exp (-(m.δ * h)) *
      (V ω * Real.exp (1 * dM S s h ω - 1 ^ 2 / 2 * dA m S s h ω)) := by
    funext ω; unfold Rr
    rw [show -(m.δ * h) - dA m S s h ω / 2 + dM S s h ω =
      -(m.δ * h) + (1 * dM S s h ω - 1 ^ 2 / 2 * dA m S s h ω) by ring, Real.exp_add]; ring
  rw [e]
  exact ⟨hr.1.const_mul _, by rw [integral_const_mul, hr.2]⟩

lemma exp_abs_le (c x : ℝ) : Real.exp (c * |x|) ≤ Real.exp (c * x) + Real.exp (-c * x) := by
  rcases abs_choice x with h | h <;> rw [h]
  · linarith [Real.exp_pos (-c * x)]
  · rw [show c * -x = -c * x by ring]; linarith [Real.exp_pos (c * x)]

lemma mo_expabs (hS : IsSetting m P S) (c : ℝ) (s h : ℝ≥0) (V : Ω → ℝ)
    (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω) (hVi : Integrable V P) :
    Integrable (fun ω => V ω * Real.exp (c * |dM S s h ω|)) P ∧
    ∫ ω, V ω * Real.exp (c * |dM S s h ω|) ∂P ≤
      2 * Real.exp (c ^ 2 / 2 * (smax m * h)) * ∫ ω, V ω ∂P := by
  have hR := reg_of m P S hS
  have hp := ratio_h m hS c s h V hVm hV0 hVi
  have hm := ratio_h m hS (-c) s h V hVm hV0 hVi
  set K := Real.exp (c ^ 2 / 2 * (smax m * h)) with hK
  have hKm : Real.exp ((-c) ^ 2 / 2 * (smax m * h)) = K := by rw [neg_sq]
  have hpt : ∀ ω, V ω * Real.exp (c * |dM S s h ω|) ≤
      K * (V ω * Real.exp (c * dM S s h ω - c ^ 2 / 2 * dA m S s h ω) +
        V ω * Real.exp (-c * dM S s h ω - (-c) ^ 2 / 2 * dA m S s h ω)) := by
    intro ω
    have ha := (dA_bounds m hR s h ω).2
    have e1 := exp_le_r c (dM S s h ω) (dA m S s h ω) _ ha
    have e2 := exp_le_r (-c) (dM S s h ω) (dA m S s h ω) _ ha
    rw [hKm] at e2
    have e3 := exp_abs_le c (dM S s h ω)
    have hv := hV0 ω
    nlinarith [mul_le_mul_of_nonneg_left e1 hv, mul_le_mul_of_nonneg_left e2 hv,
      mul_le_mul_of_nonneg_left e3 hv]
  have hmeas : Measurable fun ω => V ω * Real.exp (c * |dM S s h ω|) :=
    (hVm.mono (S.ℱ.le s) le_rfl).mul (((dM_meas hR s h).abs.const_mul c).exp)
  have hint : Integrable (fun ω => V ω * Real.exp (c * |dM S s h ω|)) P :=
    ((hp.1.add hm.1).const_mul K).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hV0 ω) (Real.exp_pos _).le)]
        exact hpt ω)
  refine ⟨hint, ?_⟩
  calc ∫ ω, V ω * Real.exp (c * |dM S s h ω|) ∂P
      ≤ ∫ ω, K * (V ω * Real.exp (c * dM S s h ω - c ^ 2 / 2 * dA m S s h ω) +
        V ω * Real.exp (-c * dM S s h ω - (-c) ^ 2 / 2 * dA m S s h ω)) ∂P :=
        integral_mono hint ((hp.1.add hm.1).const_mul K) hpt
    _ = 2 * K * ∫ ω, V ω ∂P := by
        rw [integral_const_mul, integral_add hp.1 hm.1, hp.2, hm.2]; ring

lemma pow_le_fact_exp (x r : ℝ) (hr : 0 < r) (k : ℕ) :
    |x| ^ k ≤ (k.factorial : ℝ) * r ^ k * Real.exp (|x| / r) := by
  have h1 := Real.pow_div_factorial_le_exp _ (div_nonneg (abs_nonneg x) hr.le) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h1
  calc |x| ^ k ≤ Real.exp (|x| / r) * (r ^ k * (k.factorial : ℝ)) := h1
    _ = _ := by ring

lemma mo_mom (hS : IsSetting m P S) (k : ℕ) (c0 : ℝ) (hc0 : 0 ≤ c0) (s h : ℝ≥0)
    (hh0 : 0 < (h : ℝ)) (hh1 : (h : ℝ) ≤ 1) (V : Ω → ℝ)
    (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω) (hVi : Integrable V P) :
    Integrable (fun ω => V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|))) P ∧
    ∫ ω, V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|)) ∂P ≤
      (k.factorial : ℝ) * (2 * Real.exp ((1 + c0) ^ 2 / 2 * smax m)) * Real.sqrt h ^ k *
        ∫ ω, V ω ∂P := by
  have hR := reg_of m P S hS
  set r := Real.sqrt h with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hh0
  have hr1 : r ≤ 1 := Real.sqrt_le_one.2 hh1
  have hrr : r ^ 2 = h := Real.sq_sqrt hh0.le
  set c := 1 / r + c0 with hc
  have hE := mo_expabs m hS c s h V hVm hV0 hVi
  have hpt : ∀ ω, V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|)) ≤
      ((k.factorial : ℝ) * r ^ k) * (V ω * Real.exp (c * |dM S s h ω|)) := by
    intro ω
    have h1 := pow_le_fact_exp (dM S s h ω) r hr0 k
    have e : Real.exp (|dM S s h ω| / r) * Real.exp (c0 * |dM S s h ω|) =
        Real.exp (c * |dM S s h ω|) := by
      rw [← Real.exp_add]; congr 1; rw [hc]; ring
    have hv := hV0 ω
    have he := Real.exp_pos (c0 * |dM S s h ω|)
    calc V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|))
        ≤ V ω * ((k.factorial : ℝ) * r ^ k * Real.exp (|dM S s h ω| / r) *
            Real.exp (c0 * |dM S s h ω|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 he.le) hv
      _ = _ := by rw [mul_assoc ((k.factorial : ℝ) * r ^ k), e]; ring
  have hmeas : Measurable fun ω => V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|)) :=
    (hVm.mono (S.ℱ.le s) le_rfl).mul (((dM_meas hR s h).abs.pow_const k).mul
      (((dM_meas hR s h).abs.const_mul c0).exp))
  have hint : Integrable (fun ω => V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|))) P :=
    (hE.1.const_mul _).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hV0 ω) (by positivity))]
      exact hpt ω)
  refine ⟨hint, ?_⟩
  have hcK : Real.exp (c ^ 2 / 2 * (smax m * h)) ≤ Real.exp ((1 + c0) ^ 2 / 2 * smax m) := by
    apply Real.exp_le_exp.2
    have h1 : c ^ 2 * h = (1 + c0 * r) ^ 2 := by
      rw [← hrr, hc]; field_simp
    have h2 : (1 + c0 * r) ^ 2 ≤ (1 + c0) ^ 2 := by
      have : c0 * r ≤ c0 := by nlinarith
      have : 0 ≤ c0 * r := by positivity
      nlinarith
    have hs := smax_nonneg m
    calc c ^ 2 / 2 * (smax m * h) = (c ^ 2 * h) / 2 * smax m := by ring
      _ ≤ (1 + c0) ^ 2 / 2 * smax m := by rw [h1]; gcongr
  have hIV : 0 ≤ ∫ ω, V ω ∂P := integral_nonneg hV0
  calc ∫ ω, V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|)) ∂P
      ≤ ∫ ω, ((k.factorial : ℝ) * r ^ k) * (V ω * Real.exp (c * |dM S s h ω|)) ∂P :=
        integral_mono hint (hE.1.const_mul _) hpt
    _ = ((k.factorial : ℝ) * r ^ k) * ∫ ω, V ω * Real.exp (c * |dM S s h ω|) ∂P :=
        integral_const_mul _ _
    _ ≤ ((k.factorial : ℝ) * r ^ k) * (2 * Real.exp ((1 + c0) ^ 2 / 2 * smax m) * ∫ ω, V ω ∂P) := by
        gcongr
        exact hE.2.trans (by gcongr)
    _ = _ := by ring

lemma mo_markov (hS : IsSetting m P S) (s h : ℝ≥0) (k : Fin 2) (V : Ω → ℝ)
    (hVm : Measurable[S.ℱ s] V) (hVi : Integrable V P) :
    ∫ ω, V ω * (S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) ω ∂P =
      ∫ ω, V ω * twoStateTrans m.p (h : ℝ) (S.ε s ω) k ∂P := by
  haveI : IsProbabilityMeasure P := hS.1
  have hR := reg_of m P S hS
  have hmk := hS.2.2.2.1.2.2.2 s h k
  set g := (S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) with hg
  have hgm : Measurable g :=
    measurable_const.indicator ((hR.adapt (s + h)).mono (S.ℱ.le _) le_rfl (measurableSet_singleton k))
  have hgb : ∀ ω, ‖g ω‖ ≤ 1 := fun ω => by
    rw [hg]; by_cases hω : ω ∈ S.ε (s + h) ⁻¹' {k} <;> simp [hω]
  have hgi : Integrable g P := (integrable_const (1 : ℝ)).mono' hgm.aestronglyMeasurable
    (ae_of_all _ hgb)
  have hVg : Integrable (V * g) P := by
    have := hVi.bdd_mul (c := 1) hgm.aestronglyMeasurable (ae_of_all _ hgb)
    rw [mul_comm]; exact this
  calc ∫ ω, V ω * g ω ∂P = ∫ ω, (V * g) ω ∂P := rfl
    _ = ∫ ω, (P[V * g | S.ℱ s]) ω ∂P := (integral_condExp (S.ℱ.le s)).symm
    _ = ∫ ω, (V * P[g | S.ℱ s]) ω ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hVm.stronglyMeasurable hVg hgi)
    _ = ∫ ω, V ω * twoStateTrans m.p (h : ℝ) (S.ε s ω) k ∂P :=
        integral_congr_ae (hmk.mono fun ω hω => by simp only [Pi.mul_apply, hω])

end MO

section MO2

lemma pi_bounds (p : Fin 2 → ℝ) (hp : ∀ j, 0 < p j) (j : Fin 2) :
    0 ≤ twoStatePi p j ∧ twoStatePi p j ≤ 1 := by
  have h0 := hp 0; have h1 := hp 1
  fin_cases j <;> simp [twoStatePi] <;> constructor <;>
    first | positivity | (rw [div_le_one (by linarith)]; linarith)

lemma trans_diag (p : Fin 2 → ℝ) (hp : ∀ j, 0 < p j) {t : ℝ} (ht : 0 ≤ t) (j : Fin 2) :
    0 ≤ 1 - twoStateTrans p t j j ∧ 1 - twoStateTrans p t j j ≤ (p 0 + p 1) * t := by
  obtain ⟨hπ0, hπ1⟩ := pi_bounds p hp j
  have hl : 0 < p 0 + p 1 := by linarith [hp 0, hp 1]
  have he : Real.exp (-(p 0 + p 1) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have he2 : 1 - (p 0 + p 1) * t ≤ Real.exp (-(p 0 + p 1) * t) := by
    have := Real.add_one_le_exp (-(p 0 + p 1) * t); linarith
  have e : 1 - twoStateTrans p t j j = (1 - twoStatePi p j) * (1 - Real.exp (-(p 0 + p 1) * t)) := by
    unfold twoStateTrans; simp; ring
  rw [e]
  refine ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
  calc (1 - twoStatePi p j) * (1 - Real.exp (-(p 0 + p 1) * t))
      ≤ 1 * (1 - Real.exp (-(p 0 + p 1) * t)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ (p 0 + p 1) * t := by linarith

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma eps_joint (hR : Reg S) : Measurable (fun p : ℝ × Ω => S.ε p.1.toNNReal p.2) := by
  refine measurable_to_countable' (fun k => ?_)
  have hm := epsG_meas S hR.adapt hR.rc (fun j => if j = k then (1 : ℝ) else 0)
  have e : (fun p : ℝ × Ω => S.ε p.1.toNNReal p.2) ⁻¹' {k} =
      (fun p : ℝ × Ω => if S.ε p.1.toNNReal p.2 = k then (1 : ℝ) else 0) ⁻¹' {1} := by
    ext p; simp
  rw [e]; exact hm (measurableSet_singleton 1)

/-- occupation time of `{ε_u ≠ ε_s}` during `[s, s+h]` -/
noncomputable def occ (S : Setting Ω) (s h : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in Icc (s : ℝ) (s + h), (if S.ε (Real.toNNReal u) ω = S.ε s ω then (0 : ℝ) else 1)

lemma occ_g_meas (hR : Reg S) (s : ℝ≥0) :
    Measurable (fun p : Ω × ℝ => if S.ε p.2.toNNReal p.1 = S.ε s p.1 then (0 : ℝ) else 1) := by
  have h1 : Measurable (fun p : Ω × ℝ => (S.ε p.2.toNNReal p.1, S.ε s p.1)) :=
    ((eps_joint hR).comp measurable_swap).prodMk
      (((hR.adapt s).mono (S.ℱ.le s) le_rfl).comp measurable_fst)
  have h2 : MeasurableSet {q : Fin 2 × Fin 2 | q.1 = q.2} := (Set.to_countable _).measurableSet
  exact Measurable.ite (h1 h2) measurable_const measurable_const

lemma occ_path_meas (hR : Reg S) (s : ℝ≥0) (ω : Ω) :
    Measurable (fun u : ℝ => if S.ε (Real.toNNReal u) ω = S.ε s ω then (0 : ℝ) else 1) :=
  (occ_g_meas hR s).comp (measurable_const.prodMk measurable_id)

lemma occ_bounds (hR : Reg S) (s h : ℝ≥0) (ω : Ω) : 0 ≤ occ S s h ω ∧ occ S s h ω ≤ h := by
  unfold occ
  constructor
  · exact setIntegral_nonneg measurableSet_Icc fun u _ => by split_ifs <;> norm_num
  · have hle : ∀ u, (if S.ε (Real.toNNReal u) ω = S.ε s ω then (0 : ℝ) else 1) ≤ 1 := fun u => by
      split_ifs <;> norm_num
    calc ∫ u in Icc (s : ℝ) (s + h), (if S.ε (Real.toNNReal u) ω = S.ε s ω then (0 : ℝ) else 1)
        ≤ ∫ u in Icc (s : ℝ) (s + h), (1 : ℝ) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc
            (fun u _ => hle u)
          refine Measure.integrableOn_of_bounded (M := 1) (by simp)
            (occ_path_meas hR s ω).aestronglyMeasurable ?_
          exact ae_of_all _ fun u => by
            rw [Real.norm_eq_abs]; split_ifs <;> norm_num
      _ = h := by simp

lemma toNNReal_split (s : ℝ≥0) {u : ℝ} (hu : (s : ℝ) ≤ u) :
    Real.toNNReal u = s + Real.toNNReal (u - s) := by
  apply NNReal.coe_injective
  push_cast
  rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith)]; ring

lemma mo_jump (hS : IsSetting m P S) (hp : ∀ j, 0 < m.p j) (s h : ℝ≥0) (V : Ω → ℝ)
    (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω) (hVi : Integrable V P) :
    ∫ ω, V ω * (if S.ε (s + h) ω = S.ε s ω then (0 : ℝ) else 1) ∂P ≤
      (m.p 0 + m.p 1) * h * ∫ ω, V ω ∂P := by
  have hR := reg_of m P S hS
  have hεs : Measurable[S.ℱ s] (S.ε s) := hR.adapt s
  -- V_k
  set Vk : Fin 2 → Ω → ℝ := fun k ω => V ω * (if S.ε s ω = k then (1 : ℝ) else 0) with hVk
  have hVkm : ∀ k, Measurable[S.ℱ s] (Vk k) := fun k =>
    hVm.mul (Measurable.ite (hεs (measurableSet_singleton k)) measurable_const measurable_const)
  have hVk0 : ∀ k ω, 0 ≤ Vk k ω := fun k ω => mul_nonneg (hV0 ω) (by split_ifs <;> norm_num)
  have hVkb : ∀ k ω, ‖Vk k ω‖ ≤ ‖V ω‖ := fun k ω => by
    simp only [hVk, norm_mul]; split_ifs <;> simp
  have hVki : ∀ k, Integrable (Vk k) P := fun k =>
    hVi.norm.mono' ((hVkm k).mono (S.ℱ.le s) le_rfl).aestronglyMeasurable (ae_of_all _ (hVkb k))
  have hmk := fun k => mo_markov m hS s h k (Vk k) (hVkm k) (hVki k)
  have hind : ∀ k, Measurable ((S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ))) := fun k =>
    measurable_const.indicator ((hR.adapt (s + h)).mono (S.ℱ.le _) le_rfl (measurableSet_singleton k))
  have hindb : ∀ k ω, ‖(S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) ω‖ ≤ 1 := fun k ω => by
    by_cases hω : ω ∈ S.ε (s + h) ⁻¹' {k} <;> simp [hω]
  have hI1 : ∀ k, Integrable (fun ω => Vk k ω * (S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) ω) P :=
    fun k => by
      have := (hVki k).bdd_mul (c := 1) (hind k).aestronglyMeasurable (ae_of_all _ (hindb k))
      exact this.congr (ae_of_all _ fun ω => by ring)
  -- pointwise identities
  have hpt : ∀ ω, V ω * (if S.ε (s + h) ω = S.ε s ω then (0 : ℝ) else 1) =
      ∑ k, (Vk k ω - Vk k ω * (S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) ω) := by
    intro ω
    simp only [Fin.sum_univ_two, hVk, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
    rcases Fin.exists_fin_two.1 ⟨S.ε s ω, rfl⟩ with h0 | h1
    · rw [h0]; split_ifs <;> simp_all
    · rw [h1]; split_ifs <;> simp_all
  have hpt2 : ∀ k ω, Vk k ω * twoStateTrans m.p (h : ℝ) (S.ε s ω) k =
      Vk k ω * twoStateTrans m.p (h : ℝ) k k := by
    intro k ω; simp only [hVk]; split_ifs with hh
    · rw [hh]
    · simp
  have hb : ∀ k ω, Vk k ω * (1 - twoStateTrans m.p (h : ℝ) k k) ≤ (m.p 0 + m.p 1) * h * Vk k ω :=
    fun k ω => by
      have := (trans_diag m.p hp (NNReal.coe_nonneg h) k).2
      nlinarith [hVk0 k ω]
  have hTi : ∀ k, Integrable (fun ω => Vk k ω * twoStateTrans m.p (h : ℝ) k k) P :=
    fun k => (hVki k).mul_const _
  calc ∫ ω, V ω * (if S.ε (s + h) ω = S.ε s ω then (0 : ℝ) else 1) ∂P
      = ∑ k, (∫ ω, Vk k ω ∂P - ∫ ω, Vk k ω * (S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) ω ∂P) := by
        rw [integral_congr_ae (ae_of_all _ hpt)]
        have := integral_finsetSum (μ := P) Finset.univ
          (f := fun k ω => Vk k ω - Vk k ω * (S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) ω)
          (fun k _ => (hVki k).sub (hI1 k))
        rw [this]
        exact Finset.sum_congr rfl fun k _ => integral_sub (hVki k) (hI1 k)
    _ = ∑ k, ∫ ω, Vk k ω * (1 - twoStateTrans m.p (h : ℝ) k k) ∂P := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hmk k, integral_congr_ae (ae_of_all _ (hpt2 k))]
        have e : (fun ω => Vk k ω * (1 - twoStateTrans m.p (h : ℝ) k k)) =
            fun ω => Vk k ω - Vk k ω * twoStateTrans m.p (h : ℝ) k k := by funext ω; ring
        rw [e, integral_sub (hVki k) (hTi k)]
    _ ≤ ∑ k, ∫ ω, (m.p 0 + m.p 1) * h * Vk k ω ∂P := by
        refine Finset.sum_le_sum fun k _ => integral_mono ((hVki k).mul_const _)
          ((hVki k).const_mul _) (hb k)
    _ = (m.p 0 + m.p 1) * h * ∫ ω, V ω ∂P := by
        simp only [integral_const_mul, ← Finset.mul_sum]
        congr 1
        have := integral_finsetSum (μ := P) Finset.univ (f := fun k ω => Vk k ω) (fun k _ => hVki k)
        rw [← this]
        congr 1; funext ω
        simp only [Fin.sum_univ_two, hVk]
        rcases Fin.exists_fin_two.1 ⟨S.ε s ω, rfl⟩ with h0 | h1
        · rw [h0]; simp
        · rw [h1]; simp

lemma occ_meas (hR : Reg S) (s h : ℝ≥0) : Measurable (occ S s h) := by
  have := (occ_g_meas hR s).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Icc (s : ℝ) (s + h)))
  exact this.measurable

lemma mo_occ (hS : IsSetting m P S) (hp : ∀ j, 0 < m.p j) (s h : ℝ≥0) (V : Ω → ℝ)
    (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω) (hVi : Integrable V P) :
    Integrable (fun ω => V ω * occ S s h ω) P ∧
    ∫ ω, V ω * occ S s h ω ∂P ≤ (m.p 0 + m.p 1) * h ^ 2 * ∫ ω, V ω ∂P := by
  haveI : IsProbabilityMeasure P := hS.1
  have hR := reg_of m P S hS
  have hVm' : Measurable V := hVm.mono (S.ℱ.le s) le_rfl
  set g : Ω → ℝ → ℝ := fun ω u => if S.ε (Real.toNNReal u) ω = S.ε s ω then (0 : ℝ) else 1 with hg
  have hgm : Measurable (Function.uncurry g) := occ_g_meas hR s
  have hg01 : ∀ ω u, 0 ≤ g ω u ∧ g ω u ≤ 1 := fun ω u => by
    simp only [hg]; split_ifs <;> norm_num
  set ν := volume.restrict (Icc (s : ℝ) (s + h)) with hν
  haveI : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have hint : Integrable V P ∧ Integrable (fun ω => V ω * occ S s h ω) P := by
    refine ⟨hVi, hVi.mul_bdd (c := h) (occ_meas hR s h).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_) |>.congr (ae_of_all _ fun ω => rfl)⟩
    obtain ⟨a, b⟩ := occ_bounds hR s h ω
    rw [Real.norm_eq_abs, abs_of_nonneg a]; exact b
  refine ⟨hint.2, ?_⟩
  have hF : Integrable (Function.uncurry fun ω u => V ω * g ω u) (P.prod ν) := by
    have h1 : Integrable (fun z : Ω × ℝ => V z.1 * (1 : ℝ)) (P.prod ν) :=
      hVi.mul_prod (integrable_const (1 : ℝ))
    refine h1.mono' ((hVm'.comp measurable_fst).mul hgm).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [show (Function.uncurry fun ω u => V ω * g ω u) z = V z.1 * g z.1 z.2 from rfl]
    simp only [mul_one, norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (hV0 z.1), abs_of_nonneg (hg01 z.1 z.2).1]
    exact mul_le_of_le_one_right (hV0 z.1) (hg01 z.1 z.2).2
  have hswap := integral_integral_swap hF
  have e1 : ∫ ω, V ω * occ S s h ω ∂P = ∫ ω, ∫ u, V ω * g ω u ∂ν ∂P := by
    congr 1; funext ω; rw [integral_const_mul]; rfl
  rw [e1, hswap]
  have hb : ∀ u ∈ Icc (s : ℝ) (s + h), ∫ ω, V ω * g ω u ∂P ≤ (m.p 0 + m.p 1) * h * ∫ ω, V ω ∂P := by
    intro u hu
    have hs := toNNReal_split s hu.1
    have hj := mo_jump m hS hp s (Real.toNNReal (u - s)) V hVm hV0 hVi
    simp only [hg, hs]
    refine hj.trans ?_
    have hle : ((Real.toNNReal (u - s) : ℝ≥0) : ℝ) ≤ h := by
      rw [Real.coe_toNNReal _ (by linarith [hu.1])]; linarith [hu.2]
    have : 0 ≤ ∫ ω, V ω ∂P := integral_nonneg (fun ω => hV0 ω)
    have hp0 : 0 ≤ m.p 0 + m.p 1 := by linarith [hp 0, hp 1]
    gcongr
  calc ∫ u, ∫ ω, V ω * g ω u ∂P ∂ν ≤ ∫ u, (m.p 0 + m.p 1) * h * ∫ ω, V ω ∂P ∂ν :=
        setIntegral_mono_on ?_ (integrable_const _) measurableSet_Icc hb
    _ = (m.p 0 + m.p 1) * h ^ 2 * ∫ ω, V ω ∂P := by
        rw [integral_const]; simp [hν, Measure.real]; ring
  exact MeasureTheory.Integrable.integral_prod_right hF

end MO2

section MO3

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma R0_bd (y : ℝ) : |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
  have h := rexp_taylor y 1
  simpa using h

lemma pow_add_le2 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  have h1 : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h2 : (max a b) ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg ha k]
    · rw [max_eq_left h]; linarith [pow_nonneg hb k]
  calc (a + b) ^ k ≤ (2 * max a b) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = 2 ^ k * (max a b) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (a ^ k + b ^ k) := by gcongr

noncomputable def cL (m : Params) : ℝ := |m.δ| + smax m

lemma cL_nonneg : 0 ≤ cL m := by unfold cL; linarith [abs_nonneg m.δ, smax_nonneg m]

lemma L_bd (hR : Reg S) (s h : ℝ≥0) (ω : Ω) :
    |-(m.δ * h) - dA m S s h ω / 2 + dM S s h ω| ≤ cL m * h + |dM S s h ω| := by
  obtain ⟨a0, a1⟩ := dA_bounds m hR s h ω
  have hδ : |m.δ * h| = |m.δ| * h := by rw [abs_mul, NNReal.abs_eq]
  have e : -(m.δ * h) - dA m S s h ω / 2 + dM S s h ω =
      (-(m.δ * h)) + (-(dA m S s h ω / 2)) + dM S s h ω := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg, abs_neg, hδ, abs_of_nonneg (by linarith : 0 ≤ dA m S s h ω / 2)]
  have := smax_nonneg m
  unfold cL; nlinarith

lemma sqrt_ge_self {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) : h ≤ Real.sqrt h := by
  have := Real.sqrt_le_one.2 h1
  have hs := Real.sq_sqrt h0
  have := Real.sqrt_nonneg h
  nlinarith

lemma mo_Rk (hS : IsSetting m P S) (k j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (s h : ℝ≥0), 0 < (h : ℝ) → (h : ℝ) ≤ 1 → ∀ V : Ω → ℝ, Measurable[S.ℱ s] V →
      (∀ ω, 0 ≤ V ω) → Integrable V P →
      Integrable (fun ω => V ω * (|Rr m S s h ω - 1| ^ k * Rr m S s h ω ^ j)) P ∧
      ∫ ω, V ω * (|Rr m S s h ω - 1| ^ k * Rr m S s h ω ^ j) ∂P ≤
        C * Real.sqrt h ^ k * ∫ ω, V ω ∂P := by
  have hR := reg_of m P S hS
  set c0 : ℝ := (k : ℝ) + j with hc0
  have hc00 : 0 ≤ c0 := by positivity
  set K1 : ℝ := 2 ^ k * Real.exp (c0 * cL m) with hK1
  have hcl := cL_nonneg m
  have hsm := smax_nonneg m
  refine ⟨K1 * (cL m ^ k * (2 * Real.exp (c0 ^ 2 / 2 * smax m)) +
    (k.factorial : ℝ) * (2 * Real.exp ((1 + c0) ^ 2 / 2 * smax m))), by positivity, ?_⟩
  intro s h hh0 hh1 V hVm hV0 hVi
  set t := Real.sqrt h with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hht : (h : ℝ) ≤ t := sqrt_ge_self (NNReal.coe_nonneg h) hh1
  have hE := mo_expabs m hS c0 s h V hVm hV0 hVi
  have hM := mo_mom m hS k c0 hc00 s h hh0 hh1 V hVm hV0 hVi
  have hpt : ∀ ω, V ω * (|Rr m S s h ω - 1| ^ k * Rr m S s h ω ^ j) ≤
      K1 * (cL m ^ k * t ^ k * (V ω * Real.exp (c0 * |dM S s h ω|)) +
        V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|))) := by
    intro ω
    set L := -(m.δ * h) - dA m S s h ω / 2 + dM S s h ω with hL
    set d := dM S s h ω with hd
    have hRL : Rr m S s h ω = Real.exp L := rfl
    have hLb := L_bd m hR s h ω
    have h1 : |Rr m S s h ω - 1| ^ k * Rr m S s h ω ^ j ≤ |L| ^ k * Real.exp (c0 * |L|) := by
      rw [hRL]
      have a := R0_bd L
      have b : Real.exp L ^ j ≤ Real.exp |L| ^ j :=
        pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (le_abs_self L)) j
      calc |Real.exp L - 1| ^ k * Real.exp L ^ j ≤ (|L| * Real.exp |L|) ^ k * Real.exp |L| ^ j := by
            gcongr
        _ = |L| ^ k * Real.exp (c0 * |L|) := by
            rw [mul_pow, mul_assoc, ← pow_add, ← Real.exp_nat_mul, hc0]; push_cast; ring_nf
    have h2 : |L| ^ k * Real.exp (c0 * |L|) ≤
        (cL m * h + |d|) ^ k * Real.exp (c0 * (cL m * h + |d|)) := by
      gcongr
    have h3 : (cL m * h + |d|) ^ k ≤ 2 ^ k * (cL m ^ k * t ^ k + |d| ^ k) := by
      refine (pow_add_le2 _ _ (by positivity) (abs_nonneg _) k).trans ?_
      gcongr
      rw [mul_pow]; gcongr
    have h4 : Real.exp (c0 * (cL m * h + |d|)) ≤ Real.exp (c0 * cL m) * Real.exp (c0 * |d|) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      have : c0 * (cL m * h) ≤ c0 * cL m := by
        apply mul_le_mul_of_nonneg_left _ hc00; nlinarith
      nlinarith
    have hv := hV0 ω
    have hall := h1.trans (h2.trans (mul_le_mul h3 h4 (Real.exp_pos _).le (by positivity)))
    calc V ω * (|Rr m S s h ω - 1| ^ k * Rr m S s h ω ^ j)
        ≤ V ω * (2 ^ k * (cL m ^ k * t ^ k + |d| ^ k) *
            (Real.exp (c0 * cL m) * Real.exp (c0 * |d|))) := mul_le_mul_of_nonneg_left hall hv
      _ = _ := by rw [hK1]; ring
  have hmeas : Measurable fun ω => V ω * (|Rr m S s h ω - 1| ^ k * Rr m S s h ω ^ j) :=
    (hVm.mono (S.ℱ.le s) le_rfl).mul
      ((((Rr_meas m hR s h).sub_const 1).abs.pow_const k).mul ((Rr_meas m hR s h).pow_const j))
  have hbi : Integrable (fun ω => K1 * (cL m ^ k * t ^ k * (V ω * Real.exp (c0 * |dM S s h ω|)) +
        V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|)))) P :=
    ((hE.1.const_mul _).add hM.1).const_mul _
  have hint : Integrable (fun ω => V ω * (|Rr m S s h ω - 1| ^ k * Rr m S s h ω ^ j)) P :=
    hbi.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hV0 ω)
        (mul_nonneg (by positivity) (pow_nonneg (Rr_pos m s h ω).le _)))]
      exact hpt ω)
  refine ⟨hint, ?_⟩
  have hIV : 0 ≤ ∫ ω, V ω ∂P := integral_nonneg (fun ω => hV0 ω)
  have hE2 : ∫ ω, V ω * Real.exp (c0 * |dM S s h ω|) ∂P ≤
      2 * Real.exp (c0 ^ 2 / 2 * smax m) * ∫ ω, V ω ∂P := by
    refine hE.2.trans ?_
    gcongr
    nlinarith
  calc ∫ ω, V ω * (|Rr m S s h ω - 1| ^ k * Rr m S s h ω ^ j) ∂P
      ≤ ∫ ω, K1 * (cL m ^ k * t ^ k * (V ω * Real.exp (c0 * |dM S s h ω|)) +
        V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|))) ∂P := integral_mono hint hbi hpt
    _ = K1 * (cL m ^ k * t ^ k * ∫ ω, V ω * Real.exp (c0 * |dM S s h ω|) ∂P +
        ∫ ω, V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|)) ∂P) := by
        rw [integral_const_mul, integral_add (hE.1.const_mul _) hM.1, integral_const_mul]
    _ ≤ K1 * (cL m ^ k * t ^ k * (2 * Real.exp (c0 ^ 2 / 2 * smax m) * ∫ ω, V ω ∂P) +
        (k.factorial : ℝ) * (2 * Real.exp ((1 + c0) ^ 2 / 2 * smax m)) * t ^ k * ∫ ω, V ω ∂P) := by
        gcongr
        exact hM.2
    _ = _ := by ring

lemma dA_eq_int (hR : Reg S) (s h : ℝ≥0) (ω : Ω) :
    dA m S s h ω = ∫ r in Ioc (s : ℝ) (s + h), m.σ (S.ε (Real.toNNReal r) ω) ^ 2 := by
  unfold dA sigSqInt
  rw [intervalIntegral.integral_interval_sub_left (sigSq_ii m hR ω _ _) (sigSq_ii m hR ω _ _),
    intervalIntegral.integral_of_le (by push_cast; linarith [NNReal.coe_nonneg h])]
  push_cast; rfl

lemma sig_diff_le (a b : Fin 2) :
    |m.σ a ^ 2 - m.σ b ^ 2| ≤ smax m * (if a = b then (0 : ℝ) else 1) := by
  split_ifs with hab
  · rw [hab]; simp
  · rw [mul_one, abs_sub_le_iff]
    have := sig_le m a; have := sig_le m b
    constructor <;> nlinarith [sq_nonneg (m.σ a), sq_nonneg (m.σ b)]

lemma dA_occ (hR : Reg S) (s h : ℝ≥0) (ω : Ω) :
    |dA m S s h ω - m.σ (S.ε s ω) ^ 2 * h| ≤ smax m * occ S s h ω := by
  rw [dA_eq_int m hR s h ω]
  have hii : IntegrableOn (fun r : ℝ => m.σ (S.ε (Real.toNNReal r) ω) ^ 2) (Ioc (s : ℝ) (s + h)) := by
    have := sigSq_ii m hR ω (s : ℝ) (s + h)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [NNReal.coe_nonneg h])).1 this
  have hc : m.σ (S.ε s ω) ^ 2 * h = ∫ r in Ioc (s : ℝ) (s + h), m.σ (S.ε s ω) ^ 2 := by
    rw [setIntegral_const]; simp [Measure.real]; ring
  have hgi : IntegrableOn (fun r : ℝ => if S.ε (Real.toNNReal r) ω = S.ε s ω then (0 : ℝ) else 1)
      (Ioc (s : ℝ) (s + h)) :=
    Measure.integrableOn_of_bounded (M := 1) (by simp)
      (occ_path_meas hR s ω).aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  rw [hc, ← integral_sub hii (integrableOn_const (by simp))]
  refine (abs_integral_le_integral_abs).trans ?_
  unfold occ
  rw [integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  refine setIntegral_mono_on (hii.sub (integrableOn_const (by simp))).abs (hgi.const_mul _)
    measurableSet_Ioc (fun r _ => sig_diff_le m _ _)

lemma exp_lip_ord {x y M : ℝ} (hxy : y ≤ x) (hx : x ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  have a := R0_bd (x - y)
  rw [abs_of_nonneg (sub_nonneg.2 hxy)] at a
  have hpos : 0 ≤ Real.exp x - Real.exp y := sub_nonneg.2 (Real.exp_le_exp.2 hxy)
  rw [abs_of_nonneg hpos, abs_of_nonneg (sub_nonneg.2 hxy)]
  have h1 : Real.exp (x - y) - 1 ≤ (x - y) * Real.exp (x - y) := (le_abs_self _).trans a
  have e : Real.exp x - Real.exp y = Real.exp y * (Real.exp (x - y) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  have e2 : Real.exp y * ((x - y) * Real.exp (x - y)) = (x - y) * Real.exp x := by
    rw [mul_left_comm, ← Real.exp_add]; ring_nf
  calc Real.exp x - Real.exp y = Real.exp y * (Real.exp (x - y) - 1) := e
    _ ≤ Real.exp y * ((x - y) * Real.exp (x - y)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (x - y) * Real.exp x := e2
    _ ≤ (x - y) * Real.exp M := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hx) (by linarith)
    _ = _ := by ring

lemma exp_lip {x y M : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  rcases le_total y x with h | h
  · exact exp_lip_ord h hx
  · rw [abs_sub_comm, abs_sub_comm x y]; exact exp_lip_ord h hy

lemma taylor_quad (a δ h A : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ A) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    |Real.exp (-(2 * (δ * h))) * Real.exp (a * h) - 2 * Real.exp (-(δ * h)) + 1 - h * a| ≤
      ((A + 2 * |δ|) ^ 2 * Real.exp (A + 2 * |δ|) + 2 * (δ ^ 2 * Real.exp |δ|)) * h ^ 2 := by
  set x1 := (a - 2 * δ) * h with hx1
  set x2 := -(δ * h) with hx2
  have e : Real.exp (-(2 * (δ * h))) * Real.exp (a * h) - 2 * Real.exp (-(δ * h)) + 1 - h * a =
      (Real.exp x1 - 1 - x1) - 2 * (Real.exp x2 - 1 - x2) := by
    rw [← Real.exp_add, hx1, hx2]; ring_nf
  rw [e]
  have b1 := R1_bd x1
  have b2 := R1_bd x2
  have hab : |a - 2 * δ| ≤ A + 2 * |δ| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg ha0, abs_mul, abs_two]; linarith
  have hx1a : |x1| ≤ A + 2 * |δ| := by
    rw [hx1, abs_mul, abs_of_nonneg hh0]
    have := abs_nonneg (a - 2 * δ)
    nlinarith
  have hx1s : x1 ^ 2 ≤ (A + 2 * |δ|) ^ 2 * h ^ 2 := by
    rw [hx1, mul_pow, ← sq_abs (a - 2 * δ)]
    gcongr
  have hx2a : |x2| ≤ |δ| := by
    rw [hx2, abs_neg, abs_mul, abs_of_nonneg hh0]
    have := abs_nonneg δ; nlinarith
  have hx2s : x2 ^ 2 = δ ^ 2 * h ^ 2 := by rw [hx2]; ring
  have c1 : |Real.exp x1 - 1 - x1| ≤ (A + 2 * |δ|) ^ 2 * Real.exp (A + 2 * |δ|) * h ^ 2 := by
    refine b1.trans ?_
    calc x1 ^ 2 * Real.exp |x1| ≤ ((A + 2 * |δ|) ^ 2 * h ^ 2) * Real.exp (A + 2 * |δ|) := by
          gcongr
      _ = _ := by ring
  have c2 : |Real.exp x2 - 1 - x2| ≤ δ ^ 2 * Real.exp |δ| * h ^ 2 := by
    refine b2.trans ?_
    rw [hx2s]
    calc δ ^ 2 * h ^ 2 * Real.exp |x2| ≤ δ ^ 2 * h ^ 2 * Real.exp |δ| := by gcongr
      _ = _ := by ring
  calc |(Real.exp x1 - 1 - x1) - 2 * (Real.exp x2 - 1 - x2)|
      ≤ |Real.exp x1 - 1 - x1| + 2 * |Real.exp x2 - 1 - x2| := by
        refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_two]
    _ ≤ _ := by nlinarith

lemma amgm_occ (r o h t : ℝ) (hr : 0 ≤ r) (ho : 0 ≤ o) (hoh : o ≤ h) (ht : 0 < t) :
    r * o ≤ (h * t * r ^ 2 + o / t) / 2 := by
  have key : 0 ≤ t * r ^ 2 + 1 / t - 2 * r := by
    have e : t * r ^ 2 + 1 / t - 2 * r = (t * r - 1) ^ 2 / t := by field_simp; ring
    rw [e]; positivity
  have h1 : r * o ≤ (t * r ^ 2 * o + o / t) / 2 := by
    have := mul_nonneg ho key
    have e2 : o / t = o * (1 / t) := by ring
    rw [e2]; nlinarith
  have h2 : t * r ^ 2 * o ≤ h * t * r ^ 2 := by
    have : 0 ≤ t * r ^ 2 := by positivity
    nlinarith
  linarith

lemma mo_sq (hS : IsSetting m P S) (hp : ∀ j, 0 < m.p j) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (s h : ℝ≥0), 0 < (h : ℝ) → (h : ℝ) ≤ 1 → ∀ V : Ω → ℝ, Measurable[S.ℱ s] V →
      (∀ ω, 0 ≤ V ω) → Integrable V P →
      |∫ ω, V ω * (Rr m S s h ω - 1) ^ 2 ∂P - h * ∫ ω, V ω * m.σ (S.ε s ω) ^ 2 ∂P| ≤
        C * Real.sqrt h ^ 3 * ∫ ω, V ω ∂P := by
  have hR := reg_of m P S hS
  set A := smax m with hA
  have hA0 : 0 ≤ A := smax_nonneg m
  set pb := m.p 0 + m.p 1 with hpb
  have hpb0 : 0 ≤ pb := by linarith [hp 0, hp 1]
  set C1 := (A + 2 * |m.δ|) ^ 2 * Real.exp (A + 2 * |m.δ|) + 2 * (m.δ ^ 2 * Real.exp |m.δ|) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  set C2 := Real.exp (2 * |m.δ|) * (A * Real.exp A * ((Real.exp (4 * A) + pb) / 2)) with hC2
  have hC20 : 0 ≤ C2 := by positivity
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro s h hh0 hh1 V hVm hV0 hVi
  have hVm' : Measurable V := hVm.mono (S.ℱ.le s) le_rfl
  set t := Real.sqrt h with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hh0
  have htt : t ^ 2 = h := Real.sq_sqrt hh0.le
  have hIV : 0 ≤ ∫ ω, V ω ∂P := integral_nonneg (fun ω => hV0 ω)
  -- the F_s-measurable weight a = σ²_{ε_s}
  have ham : Measurable[S.ℱ s] (fun ω => m.σ (S.ε s ω) ^ 2) :=
    (Measurable.of_discrete (f := fun j : Fin 2 => m.σ j ^ 2)).comp (hR.adapt s)
  have ha0 : ∀ ω, 0 ≤ m.σ (S.ε s ω) ^ 2 := fun ω => sq_nonneg _
  have haA : ∀ ω, m.σ (S.ε s ω) ^ 2 ≤ A := fun ω => sig_le m _
  -- integrability facts
  have iVa : Integrable (fun ω => V ω * m.σ (S.ε s ω) ^ 2) P :=
    hVi.mul_bdd (c := A) (ham.mono (S.ℱ.le s) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (ha0 ω)]; exact haA ω)
  set Vs : Ω → ℝ := fun ω => V ω * Real.exp (m.σ (S.ε s ω) ^ 2 * h) with hVs
  have hVsm : Measurable[S.ℱ s] Vs := hVm.mul ((ham.mul_const _).exp)
  have hVs0 : ∀ ω, 0 ≤ Vs ω := fun ω => mul_nonneg (hV0 ω) (Real.exp_pos _).le
  have iVs : Integrable Vs P :=
    hVi.mul_bdd (c := Real.exp A) ((ham.mono (S.ℱ.le s) le_rfl).mul_const _).exp.aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.2
        have := haA ω; nlinarith [ha0 ω])
  have hrs := ratio_h m hS 2 s h Vs hVsm hVs0 iVs
  have hr2 := ratio_h m hS 2 s h V hVm hV0 hVi
  have hr4 := ratio_h m hS 4 s h V hVm hV0 hVi
  have hRR := mo_R m hS s h V hVm hV0 hVi
  have hocc := mo_occ m hS hp s h V hVm hV0 hVi
  have hdAm := dA_meas m hR s h
  have hdMm := dM_meas hR s h
  have hdA : ∀ ω, 0 ≤ dA m S s h ω ∧ dA m S s h ω ≤ A := fun ω => by
    obtain ⟨a, b⟩ := dA_bounds m hR s h ω
    exact ⟨a, b.trans (by nlinarith)⟩
  -- E = e^{dA} - e^{a h}
  set E : Ω → ℝ := fun ω => Real.exp (dA m S s h ω) - Real.exp (m.σ (S.ε s ω) ^ 2 * h) with hE
  have hEm : Measurable E :=
    hdAm.exp.sub ((ham.mono (S.ℱ.le s) le_rfl).mul_const _).exp
  have hEb : ∀ ω, |E ω| ≤ A * Real.exp A * occ S s h ω := by
    intro ω
    have hx : m.σ (S.ε s ω) ^ 2 * h ≤ A := by have := haA ω; nlinarith [ha0 ω]
    refine (exp_lip (hdA ω).2 hx).trans ?_
    have := dA_occ m hR s h ω
    calc Real.exp A * |dA m S s h ω - m.σ (S.ε s ω) ^ 2 * h| ≤ Real.exp A * (A * occ S s h ω) :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = _ := by ring
  have hEb2 : ∀ ω, |E ω| ≤ Real.exp A := by
    intro ω
    have hx : m.σ (S.ε s ω) ^ 2 * h ≤ A := by have := haA ω; nlinarith [ha0 ω]
    have h1 : 1 ≤ Real.exp (dA m S s h ω) := Real.one_le_exp (hdA ω).1
    have h2 : 1 ≤ Real.exp (m.σ (S.ε s ω) ^ 2 * h) := Real.one_le_exp (by nlinarith [ha0 ω])
    have h3 := Real.exp_le_exp.2 (hdA ω).2
    have h4 := Real.exp_le_exp.2 hx
    rw [abs_le]; constructor <;> simp only [hE] <;> linarith
  set r2 : Ω → ℝ := fun ω => Real.exp (2 * dM S s h ω - 2 ^ 2 / 2 * dA m S s h ω) with hr2d
  have hr2m : Measurable r2 := ((hdMm.const_mul 2).sub (hdAm.const_mul _)).exp
  have iVr2E : Integrable (fun ω => V ω * r2 ω * E ω) P :=
    hr2.1.mul_bdd (c := Real.exp A) hEm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hEb2 ω)
  have iVsr2 : Integrable (fun ω => Vs ω * r2 ω) P := hrs.1
  have iVR : Integrable (fun ω => V ω * Rr m S s h ω) P := hRR.1
  -- pointwise expansion
  have hpt : ∀ ω, V ω * (Rr m S s h ω - 1) ^ 2 =
      Real.exp (-(2 * (m.δ * h))) * (Vs ω * r2 ω) + Real.exp (-(2 * (m.δ * h))) * (V ω * r2 ω * E ω)
        - 2 * (V ω * Rr m S s h ω) + V ω := by
    intro ω
    have eR2 : Rr m S s h ω ^ 2 = Real.exp (-(2 * (m.δ * h))) * r2 ω * Real.exp (dA m S s h ω) := by
      simp only [Rr, hr2d, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have : V ω * (Rr m S s h ω - 1) ^ 2 = V ω * Rr m S s h ω ^ 2 - 2 * (V ω * Rr m S s h ω) + V ω := by
      ring
    rw [this, eR2]; simp only [hVs, hE]; ring
  set c2 := Real.exp (-(2 * (m.δ * h))) with hc2
  have j1 : Integrable (fun ω => c2 * (Vs ω * r2 ω)) P := iVsr2.const_mul _
  have j2 : Integrable (fun ω => c2 * (V ω * r2 ω * E ω)) P := iVr2E.const_mul _
  have j3 : Integrable (fun ω => 2 * (V ω * Rr m S s h ω)) P := iVR.const_mul _
  have j12 : Integrable (fun ω => c2 * (Vs ω * r2 ω) + c2 * (V ω * r2 ω * E ω)) P := j1.add j2
  have j123 : Integrable (fun ω => c2 * (Vs ω * r2 ω) + c2 * (V ω * r2 ω * E ω)
      - 2 * (V ω * Rr m S s h ω)) P := j12.sub j3
  have I1 : ∫ ω, V ω * (Rr m S s h ω - 1) ^ 2 ∂P =
      Real.exp (-(2 * (m.δ * h))) * ∫ ω, Vs ω ∂P +
        Real.exp (-(2 * (m.δ * h))) * ∫ ω, V ω * r2 ω * E ω ∂P
        - 2 * (Real.exp (-(m.δ * h)) * ∫ ω, V ω ∂P) + ∫ ω, V ω ∂P := by
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add j123 hVi, integral_sub j12 j3,
      integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul, hRR.2,
      show (∫ ω, Vs ω * r2 ω ∂P) = ∫ ω, Vs ω ∂P from hrs.2]
  -- Taylor term
  set T1 := ∫ ω, V ω * (Real.exp (-(2 * (m.δ * h))) * Real.exp (m.σ (S.ε s ω) ^ 2 * h)
      - 2 * Real.exp (-(m.δ * h)) + 1 - h * m.σ (S.ε s ω) ^ 2) ∂P with hT1
  have hT1e : T1 = Real.exp (-(2 * (m.δ * h))) * ∫ ω, Vs ω ∂P
      - 2 * (Real.exp (-(m.δ * h)) * ∫ ω, V ω ∂P) + ∫ ω, V ω ∂P
      - h * ∫ ω, V ω * m.σ (S.ε s ω) ^ 2 ∂P := by
    have e : (fun ω => V ω * (Real.exp (-(2 * (m.δ * h))) * Real.exp (m.σ (S.ε s ω) ^ 2 * h)
        - 2 * Real.exp (-(m.δ * h)) + 1 - h * m.σ (S.ε s ω) ^ 2)) =
        fun ω => Real.exp (-(2 * (m.δ * h))) * Vs ω - 2 * Real.exp (-(m.δ * h)) * V ω + V ω
          - h * (V ω * m.σ (S.ε s ω) ^ 2) := by
      funext ω; simp only [hVs]; ring
    have k1 : Integrable (fun ω => Real.exp (-(2 * (m.δ * h))) * Vs ω) P := iVs.const_mul _
    have k2 : Integrable (fun ω => 2 * Real.exp (-(m.δ * h)) * V ω) P := hVi.const_mul _
    have k12 : Integrable (fun ω => Real.exp (-(2 * (m.δ * h))) * Vs ω
        - 2 * Real.exp (-(m.δ * h)) * V ω) P := k1.sub k2
    have k123 : Integrable (fun ω => Real.exp (-(2 * (m.δ * h))) * Vs ω
        - 2 * Real.exp (-(m.δ * h)) * V ω + V ω) P := k12.add hVi
    have k4 : Integrable (fun ω => (h : ℝ) * (V ω * m.σ (S.ε s ω) ^ 2)) P := iVa.const_mul _
    rw [hT1, e, integral_sub k123 k4, integral_add k12 hVi, integral_sub k1 k2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hT1b : |T1| ≤ C1 * h ^ 2 * ∫ ω, V ω ∂P := by
    have hpw : ∀ ω, |V ω * (Real.exp (-(2 * (m.δ * h))) * Real.exp (m.σ (S.ε s ω) ^ 2 * h)
        - 2 * Real.exp (-(m.δ * h)) + 1 - h * m.σ (S.ε s ω) ^ 2)| ≤ C1 * h ^ 2 * V ω := by
      intro ω
      rw [abs_mul, abs_of_nonneg (hV0 ω)]
      have := taylor_quad (m.σ (S.ε s ω) ^ 2) m.δ h A (ha0 ω) (haA ω) hh0.le hh1
      calc V ω * _ ≤ V ω * (C1 * h ^ 2) := mul_le_mul_of_nonneg_left this (hV0 ω)
        _ = _ := by ring
    calc |T1| ≤ ∫ ω, |V ω * (Real.exp (-(2 * (m.δ * h))) * Real.exp (m.σ (S.ε s ω) ^ 2 * h)
        - 2 * Real.exp (-(m.δ * h)) + 1 - h * m.σ (S.ε s ω) ^ 2)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, C1 * h ^ 2 * V ω ∂P := integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _)
          (hVi.const_mul _) (ae_of_all _ hpw)
      _ = _ := integral_const_mul _ _
  -- error term
  have iVocc : Integrable (fun ω => V ω * occ S s h ω) P := hocc.1
  have iVr2sq : Integrable (fun ω => V ω * r2 ω ^ 2) P := by
    refine (hr4.1.const_mul (Real.exp (4 * A))).mono'
      (hVm'.mul (hr2m.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hV0 ω) (sq_nonneg _))]
    have e : r2 ω ^ 2 = Real.exp (4 * dM S s h ω - 4 ^ 2 / 2 * dA m S s h ω) *
        Real.exp (4 * dA m S s h ω) := by
      simp only [hr2d, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [e]
    have h4 : Real.exp (4 * dA m S s h ω) ≤ Real.exp (4 * A) :=
      Real.exp_le_exp.2 (by linarith [(hdA ω).2])
    have hv := hV0 ω
    have hp4 := Real.exp_pos (4 * dM S s h ω - 4 ^ 2 / 2 * dA m S s h ω)
    calc V ω * (Real.exp (4 * dM S s h ω - 4 ^ 2 / 2 * dA m S s h ω) * Real.exp (4 * dA m S s h ω))
        ≤ V ω * (Real.exp (4 * dM S s h ω - 4 ^ 2 / 2 * dA m S s h ω) * Real.exp (4 * A)) := by
          gcongr
      _ = _ := by ring
  have hr2sq : ∫ ω, V ω * r2 ω ^ 2 ∂P ≤ Real.exp (4 * A) * ∫ ω, V ω ∂P := by
    rw [← hr4.2, ← integral_const_mul]
    refine integral_mono iVr2sq (hr4.1.const_mul _) (fun ω => ?_)
    have e : r2 ω ^ 2 = Real.exp (4 * dM S s h ω - 4 ^ 2 / 2 * dA m S s h ω) *
        Real.exp (4 * dA m S s h ω) := by
      simp only [hr2d, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    simp only
    rw [e]
    have h4 : Real.exp (4 * dA m S s h ω) ≤ Real.exp (4 * A) :=
      Real.exp_le_exp.2 (by linarith [(hdA ω).2])
    have hv := hV0 ω
    have hp4 := Real.exp_pos (4 * dM S s h ω - 4 ^ 2 / 2 * dA m S s h ω)
    calc V ω * (Real.exp (4 * dM S s h ω - 4 ^ 2 / 2 * dA m S s h ω) * Real.exp (4 * dA m S s h ω))
        ≤ V ω * (Real.exp (4 * dM S s h ω - 4 ^ 2 / 2 * dA m S s h ω) * Real.exp (4 * A)) := by
          gcongr
      _ = _ := by ring
  have hErr : |∫ ω, V ω * r2 ω * E ω ∂P| ≤ A * Real.exp A * ((Real.exp (4 * A) + pb) / 2) *
      t ^ 3 * ∫ ω, V ω ∂P := by
    have hpw : ∀ ω, |V ω * r2 ω * E ω| ≤ A * Real.exp A *
        ((h * t * (V ω * r2 ω ^ 2) + (V ω * occ S s h ω) / t) / 2) := by
      intro ω
      have hv := hV0 ω
      have hr := (Real.exp_pos (2 * dM S s h ω - 2 ^ 2 / 2 * dA m S s h ω)).le
      obtain ⟨o0, o1⟩ := occ_bounds hR s h ω
      have am := amgm_occ (r2 ω) (occ S s h ω) h t hr o0 o1 ht0
      rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg hr]
      have hAe : 0 ≤ A * Real.exp A := by positivity
      calc V ω * r2 ω * |E ω| ≤ V ω * r2 ω * (A * Real.exp A * occ S s h ω) :=
            mul_le_mul_of_nonneg_left (hEb ω) (by positivity)
        _ = A * Real.exp A * (V ω * (r2 ω * occ S s h ω)) := by ring
        _ ≤ A * Real.exp A * (V ω * ((h * t * r2 ω ^ 2 + occ S s h ω / t) / 2)) := by gcongr
        _ = _ := by ring
    have ib : Integrable (fun ω => A * Real.exp A *
        ((h * t * (V ω * r2 ω ^ 2) + (V ω * occ S s h ω) / t) / 2)) P :=
      (((iVr2sq.const_mul _).add (iVocc.div_const _)).div_const _).const_mul _
    calc |∫ ω, V ω * r2 ω * E ω ∂P| ≤ ∫ ω, |V ω * r2 ω * E ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, A * Real.exp A * ((h * t * (V ω * r2 ω ^ 2) + (V ω * occ S s h ω) / t) / 2) ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) ib (ae_of_all _ hpw)
      _ = A * Real.exp A * ((h * t * ∫ ω, V ω * r2 ω ^ 2 ∂P + (∫ ω, V ω * occ S s h ω ∂P) / t) / 2) := by
          rw [integral_const_mul, integral_div, integral_add (iVr2sq.const_mul _) (iVocc.div_const _),
            integral_const_mul, integral_div]
      _ ≤ A * Real.exp A * ((h * t * (Real.exp (4 * A) * ∫ ω, V ω ∂P) +
            (pb * h ^ 2 * ∫ ω, V ω ∂P) / t) / 2) := by
          have hAe : 0 ≤ A * Real.exp A := by positivity
          have hht : 0 ≤ (h : ℝ) * t := by positivity
          refine mul_le_mul_of_nonneg_left ?_ hAe
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          exact add_le_add (mul_le_mul_of_nonneg_left hr2sq hht)
            (div_le_div_of_nonneg_right hocc.2 ht0.le)
      _ = _ := by
          have e : pb * (h : ℝ) ^ 2 * (∫ ω, V ω ∂P) / t = pb * t ^ 3 * ∫ ω, V ω ∂P := by
            rw [div_eq_iff ht0.ne', ← htt]; ring
          rw [e, ← htt]; ring
  -- combine
  have hδe : Real.exp (-(2 * (m.δ * h))) ≤ Real.exp (2 * |m.δ|) := by
    apply Real.exp_le_exp.2
    have h1 : |m.δ * h| ≤ |m.δ| := by
      rw [abs_mul, NNReal.abs_eq]; exact mul_le_of_le_one_right (abs_nonneg _) hh1
    have h2 := neg_abs_le (m.δ * h)
    linarith only [h1, h2]
  have hkey : ∫ ω, V ω * (Rr m S s h ω - 1) ^ 2 ∂P - h * ∫ ω, V ω * m.σ (S.ε s ω) ^ 2 ∂P =
      T1 + Real.exp (-(2 * (m.δ * h))) * ∫ ω, V ω * r2 ω * E ω ∂P := by
    rw [I1, hT1e]; ring
  rw [hkey]
  have hh2 : h ^ 2 ≤ t ^ 3 := by
    rw [← htt]
    have ht1 : t ≤ 1 := Real.sqrt_le_one.2 hh1
    calc (t ^ 2) ^ 2 = t ^ 3 * t := by ring
      _ ≤ t ^ 3 * 1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
      _ = t ^ 3 := mul_one _
  calc |T1 + Real.exp (-(2 * (m.δ * h))) * ∫ ω, V ω * r2 ω * E ω ∂P|
      ≤ |T1| + Real.exp (-(2 * (m.δ * h))) * |∫ ω, V ω * r2 ω * E ω ∂P| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    _ ≤ C1 * h ^ 2 * ∫ ω, V ω ∂P + Real.exp (2 * |m.δ|) *
          (A * Real.exp A * ((Real.exp (4 * A) + pb) / 2) * t ^ 3 * ∫ ω, V ω ∂P) :=
        add_le_add hT1b (mul_le_mul hδe hErr (abs_nonneg _) (Real.exp_pos _).le)
    _ ≤ C1 * t ^ 3 * ∫ ω, V ω ∂P + Real.exp (2 * |m.δ|) *
          (A * Real.exp A * ((Real.exp (4 * A) + pb) / 2) * t ^ 3 * ∫ ω, V ω ∂P) :=
        add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh2 hC10) hIV) _
    _ = (C1 + C2) * t ^ 3 * ∫ ω, V ω ∂P := by rw [hC2]; ring

end MO3

lemma Y_ratio (m : Params) (S : Setting Ω) (s h : ℝ≥0) (ω : Ω) :
    Y m S 1 (s + h) ω / Y m S 1 s ω = Rr m S s h ω := by
  unfold Y Rr dA dM
  rw [one_mul, one_mul, ← Real.exp_sub]; congr 1; push_cast; ring

end MFIrrevOS

open MFIrrevOS MFIrrev.Equilibrium in
theorem solution (m : Params)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s h : ℝ≥0), 0 < (h : ℝ) → (h : ℝ) ≤ 1 →
      ∀ V : Ω → ℝ, Measurable[S.ℱ s] V → (∀ ω, 0 ≤ V ω) → Integrable V P →
      Integrable (fun ω => V ω * (|Y m S 1 (s + h) ω / Y m S 1 s ω - 1| ^ k *
          (Y m S 1 (s + h) ω / Y m S 1 s ω) ^ j)) P ∧
      ∫ ω, V ω * (|Y m S 1 (s + h) ω / Y m S 1 s ω - 1| ^ k *
          (Y m S 1 (s + h) ω / Y m S 1 s ω) ^ j) ∂P ≤ C * Real.sqrt h ^ k * ∫ ω, V ω ∂P := by
  obtain ⟨C, hC, h⟩ := mo_Rk m hS k j
  refine ⟨C, hC, fun s h0 hh0 hh1 V hVm hV0 hVi => ?_⟩
  simp only [Y_ratio]
  exact h s h0 hh0 hh1 V hVm hV0 hVi
