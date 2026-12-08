-- Prove2me | solution 1 for MFIrrev.Equilibrium.verif_finite_ge_barrier
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:10:02.981688+00:00
-- url     : https://prove2.me/submissions/3d671b92-e1ca-490e-bd89-07b2402871d3

import Mathlib
import Theorems.hex_69.hex_01.Thm_MFIrrev_Equilibrium_verif_discrete
import Theorems.hex_45.hex_02.Thm_MFIrrev_Equilibrium_control_bound
import Theorems.hex_65.hex_90.Thm_MFIrrev_Equilibrium_riemann_fatou_running
import Theorems.hex_1d.hex_e8.Thm_MFIrrev_Equilibrium_x_sq_riemann_upper
import Theorems.hex_64.hex_f9.Thm_MFIrrev_Equilibrium_tail_riemann_upper
import Theorems.hex_3a.hex_55.Thm_MFIrrev_Equilibrium_barrier_isControl
import Theorems.hex_5c.hex_4d.Thm_MFIrrev_Equilibrium_exp_sup_bound
import Theorems.hex_92.hex_a8.Thm_MFIrrev_Equilibrium_verif_discrete_ge
import Theorems.hex_5c.hex_5e.Thm_MFIrrev_Equilibrium_barrier_err_tendsto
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

end WIN

section AN

end AN

section MO

noncomputable def dM (S : Setting Ω) (s h : ℝ≥0) (ω : Ω) : ℝ := S.M (s + h) ω - S.M s ω
noncomputable def dA (m : Params) (S : Setting Ω) (s h : ℝ≥0) (ω : Ω) : ℝ :=
  sigSqInt m S (s + h) ω - sigSqInt m S s ω
/-- `Y_{s+h} / Y_s` -/
noncomputable def Rr (m : Params) (S : Setting Ω) (s h : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-(m.δ * h) - dA m S s h ω / 2 + dM S s h ω)

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma dM_meas (hR : Reg S) (s h : ℝ≥0) : Measurable (dM S s h) :=
  (hR.Mmeas (s + h)).sub (hR.Mmeas s)

lemma dA_meas (hR : Reg S) (s h : ℝ≥0) : Measurable (dA m S s h) :=
  (sigSqInt_meas m hR (s + h)).sub (sigSqInt_meas m hR s)

lemma Rr_meas (hR : Reg S) (s h : ℝ≥0) : Measurable (Rr m S s h) :=
  (((measurable_const.sub ((dA_meas m hR s h).div_const 2)).add (dM_meas hR s h))).exp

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

end MO

section MO2

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

end MO2

section MO3

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

end MO3

section ST

end ST

section WF

end WF

section HLP

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

end HLP

section TAIL

end TAIL

section JMP

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

end JMP

section DIF

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

end DIF

section LOC

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

end LOC
section FULL

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

end FULL

section CMP

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma amgm_R (w r l : ℝ) (hw : 0 ≤ w) (hl : 0 < l) :
    w * r ≤ l / 2 * (w * r ^ 2) + 1 / (2 * l) * w := by
  have h1 : 0 ≤ (l * r - 1) ^ 2 := sq_nonneg _
  have h2 : 2 * l * r ≤ l ^ 2 * r ^ 2 + 1 := by nlinarith
  have h3 : w * (2 * l * r) ≤ w * (l ^ 2 * r ^ 2 + 1) := mul_le_mul_of_nonneg_left h2 hw
  have e : l / 2 * (w * r ^ 2) + 1 / (2 * l) * w = (w * (l ^ 2 * r ^ 2 + 1)) / (2 * l) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith

lemma mo_R2_lower (hS : IsSetting m P S) (s h : ℝ≥0) (W : Ω → ℝ)
    (hWm : Measurable[S.ℱ s] W) (hW0 : ∀ ω, 0 ≤ W ω) (hWi : Integrable W P) :
    ENNReal.ofReal (Real.exp (-(2 * (m.δ * h))) * ∫ ω, W ω ∂P) ≤
      ∫⁻ ω, ENNReal.ofReal (W ω * Rr m S s h ω ^ 2) ∂P := by
  have hR := reg_of m P S hS
  obtain ⟨i1, e1⟩ := mo_R m hS s h W hWm hW0 hWi
  have hWm' : Measurable W := hWm.mono (S.ℱ.le s) le_rfl
  have hRm : Measurable (Rr m S s h) := Rr_meas m hR s h
  by_cases hfin : ∫⁻ ω, ENNReal.ofReal (W ω * Rr m S s h ω ^ 2) ∂P = ⊤
  · rw [hfin]; exact le_top
  have i2 : Integrable (fun ω => W ω * Rr m S s h ω ^ 2) P := by
    refine ⟨(hWm'.mul (hRm.pow_const 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => mul_nonneg (hW0 ω) (sq_nonneg _))]
    exact lt_top_iff_ne_top.2 hfin
  rw [← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun ω => mul_nonneg (hW0 ω) (sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  set l := Real.exp (m.δ * h) with hl
  have hl0 : 0 < l := Real.exp_pos _
  have hpt : ∀ ω, W ω * Rr m S s h ω ≤ l / 2 * (W ω * Rr m S s h ω ^ 2) + 1 / (2 * l) * W ω :=
    fun ω => amgm_R (W ω) _ l (hW0 ω) hl0
  have i3 : Integrable (fun ω => l / 2 * (W ω * Rr m S s h ω ^ 2) + 1 / (2 * l) * W ω) P :=
    (i2.const_mul (l / 2)).add (hWi.const_mul (1 / (2 * l)))
  have hint := integral_mono i1 i3 hpt
  rw [integral_add (i2.const_mul (l / 2)) (hWi.const_mul (1 / (2 * l))), integral_const_mul,
    integral_const_mul, e1] at hint
  have hIW : 0 ≤ ∫ ω, W ω ∂P := integral_nonneg hW0
  have el : Real.exp (-(m.δ * h)) = 1 / l := by rw [hl, Real.exp_neg, one_div]
  have e2 : Real.exp (-(2 * (m.δ * h))) = 1 / l ^ 2 := by
    rw [hl, ← Real.exp_nat_mul, Real.exp_neg, one_div]; push_cast; ring_nf
  rw [el] at hint
  rw [e2]
  set J := ∫ ω, W ω * Rr m S s h ω ^ 2 ∂P
  set I0 := ∫ ω, W ω ∂P
  have : 1 / l * I0 / 2 ≤ l / 2 * J := by
    have : 1 / (2 * l) * I0 = 1 / l * I0 / 2 := by field_simp
    linarith
  have h3 : 1 / l ^ 2 * I0 = (1 / l * I0 / 2) * (2 / l) := by field_simp
  rw [h3]
  calc (1 / l * I0 / 2) * (2 / l) ≤ (l / 2 * J) * (2 / l) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = J := by field_simp

lemma X_ratio (x : ℝ) (I : ℝ≥0 → Ω → ℝ) (s h : ℝ≥0) (ω : Ω) :
    X m S x I (s + h) ω = X m S x I s ω * Rr m S s h ω * Real.exp (I (s + h) ω - I s ω) := by
  unfold X Rr dA dM
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring

lemma X_adapt (hS : IsSetting m P S) (x : ℝ) (I : ℝ≥0 → Ω → ℝ)
    (hIa : ∀ t, Measurable[S.ℱ t] (I t)) (t : ℝ≥0) : Measurable[S.ℱ t] (X m S x I t) := by
  unfold X
  exact measurable_const.mul ((((measurable_const.add ((sig_adapt m hS t).div_const 2)).neg).add
    (M_adapt m hS t)).add (hIa t)).exp

lemma x2_comp (hS : IsSetting m P S) (x : ℝ) (I : ℝ≥0 → Ω → ℝ)
    (hIa : ∀ t, Measurable[S.ℱ t] (I t)) (hImono : ∀ ω, Monotone fun t => I t ω)
    (s h : ℝ≥0) (V : Ω → ℝ) (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω) :
    ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I s ω ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * (m.δ * h))) *
        ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I (s + h) ω ^ 2) ∂P := by
  haveI := hS.1
  set U : Ω → ℝ := fun ω => V ω * X m S x I s ω ^ 2 with hU
  have hUm : Measurable[S.ℱ s] U := hVm.mul ((X_adapt m hS x I hIa s).pow_const 2)
  have hU0 : ∀ ω, 0 ≤ U ω := fun ω => mul_nonneg (hV0 ω) (sq_nonneg _)
  set W : ℕ → Ω → ℝ := fun n ω => min (U ω) n with hW
  have hWm : ∀ n, Measurable[S.ℱ s] (W n) := fun n => hUm.min measurable_const
  have hWm' : ∀ n, Measurable (W n) := fun n => (hWm n).mono (S.ℱ.le s) le_rfl
  have hW0 : ∀ n ω, 0 ≤ W n ω := fun n ω => le_min (hU0 ω) (Nat.cast_nonneg n)
  have hWi : ∀ n, Integrable (W n) P := fun n =>
    (integrable_const (n : ℝ)).mono' (hWm' n).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hW0 n ω)]; exact min_le_right _ _)
  have key : ∀ n, ∫⁻ ω, ENNReal.ofReal (W n ω) ∂P ≤ ENNReal.ofReal (Real.exp (2 * (m.δ * h))) *
      ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I (s + h) ω ^ 2) ∂P := by
    intro n
    have h1 := mo_R2_lower m hS s h (W n) (hWm n) (hW0 n) (hWi n)
    have h2 : ∫⁻ ω, ENNReal.ofReal (W n ω * Rr m S s h ω ^ 2) ∂P ≤
        ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I (s + h) ω ^ 2) ∂P := by
      refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
      have hr : 0 ≤ Rr m S s h ω ^ 2 := sq_nonneg _
      have a1 : W n ω * Rr m S s h ω ^ 2 ≤ U ω * Rr m S s h ω ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hr
      have hE : 1 ≤ Real.exp (I (s + h) ω - I s ω) ^ 2 := by
        have : 0 ≤ I (s + h) ω - I s ω := sub_nonneg.2 (hImono ω (le_add_of_nonneg_right h.2))
        have := Real.one_le_exp this
        nlinarith
      have a2 : U ω * Rr m S s h ω ^ 2 ≤
          U ω * Rr m S s h ω ^ 2 * Real.exp (I (s + h) ω - I s ω) ^ 2 :=
        le_mul_of_one_le_right (mul_nonneg (hU0 ω) hr) hE
      have e : V ω * X m S x I (s + h) ω ^ 2 =
          U ω * Rr m S s h ω ^ 2 * Real.exp (I (s + h) ω - I s ω) ^ 2 := by
        rw [X_ratio]; simp only [hU]; ring
      rw [e]; linarith
    rw [← ofReal_integral_eq_lintegral_ofReal (hWi n) (ae_of_all _ (hW0 n))]
    have e3 : ENNReal.ofReal (∫ ω, W n ω ∂P) = ENNReal.ofReal (Real.exp (2 * (m.δ * h))) *
        ENNReal.ofReal (Real.exp (-(2 * (m.δ * h))) * ∫ ω, W n ω ∂P) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]; simp
    rw [e3]
    gcongr
    exact h1.trans h2
  have hsup : ∀ ω, ENNReal.ofReal (U ω) = ⨆ n : ℕ, ENNReal.ofReal (W n ω) := by
    intro ω
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge (U ω)
    exact le_iSup_of_le n (le_of_eq (by simp only [hW, min_eq_left hn]))
  show ∫⁻ ω, ENNReal.ofReal (U ω) ∂P ≤ _
  rw [lintegral_congr hsup, lintegral_iSup (fun n => (hWm' n).ennreal_ofReal)
    (fun a b hab ω => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hab)))]
  exact iSup_le key

end CMP
noncomputable def F (K : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ → ℝ := fun t => Real.exp (MFIrrev.Equilibrium.ext K ω t)

section Ctrl
variable {S : Setting Ω} {K : ℝ≥0 → Ω → ℝ}

lemma F_mono (hK : IsControl S K) (ω : Ω) : Monotone (F K ω) := by
  intro s t hst
  unfold F MFIrrev.Equilibrium.ext
  apply Real.exp_le_exp.2
  by_cases ht : t < 0
  · have hs : s < 0 := lt_of_le_of_lt hst ht
    simp [hs, ht]
  · by_cases hs : s < 0
    · simp only [hs, ht, if_true, if_false]; exact hK.2.1 _ _
    · simp only [hs, ht, if_false]
      exact hK.2.2.1 ω (Real.toNNReal_le_toNNReal hst)

lemma path_rc (hK : IsControl S K) (ω : Ω) (t : ℝ) :
    ContinuousWithinAt (fun s : ℝ => K s.toNNReal ω) (Ici t) t := by
  have h := hK.2.2.2 ω t.toNNReal
  exact ContinuousWithinAt.comp (g := fun s => K s ω) (f := Real.toNNReal) h
    continuous_real_toNNReal.continuousWithinAt
    (fun s hs => Real.toNNReal_le_toNNReal hs)

lemma F_rc (hK : IsControl S K) (ω : Ω) (t : ℝ) : ContinuousWithinAt (F K ω) (Ioi t) t := by
  by_cases ht : t < 0
  · refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp [F, MFIrrev.Equilibrium.ext, show s < 0 from hs]
  · push Not at ht
    have h1 : ContinuousWithinAt (fun s : ℝ => Real.exp (K s.toNNReal ω)) (Ici t) t :=
      Real.continuous_exp.continuousAt.comp_continuousWithinAt (path_rc hK ω t)
    refine (h1.congr (fun s hs => ?_) ?_).mono Ioi_subset_Ici_self
    · have : ¬ s < 0 := not_lt.2 (le_trans ht hs)
      simp [F, MFIrrev.Equilibrium.ext, this]
    · have : ¬ t < 0 := not_lt.2 ht
      simp [F, MFIrrev.Equilibrium.ext, this]

lemma stieltjes_coe (hK : IsControl S K) (ω : Ω) (t : ℝ) :
    (F_mono hK ω).stieltjesFunction t = F K ω t :=
  (F_mono hK ω).continuousWithinAt_Ioi_iff_rightLim_eq.1 (F_rc hK ω t)

lemma expMeasure_eq (hK : IsControl S K) (ω : Ω) :
    MFIrrev.Equilibrium.expMeasure K ω = (F_mono hK ω).stieltjesFunction.measure := by
  unfold MFIrrev.Equilibrium.expMeasure
  exact dif_pos (F_mono hK ω)

lemma F_neg (ω : Ω) {t : ℝ} (ht : t < 0) : F K ω t = 1 := by
  simp [F, MFIrrev.Equilibrium.ext, ht]

lemma expMeasure_Iic (hK : IsControl S K) (ω : Ω) (t : ℝ) :
    MFIrrev.Equilibrium.expMeasure K ω (Iic t) = ENNReal.ofReal (F K ω t - 1) := by
  rw [expMeasure_eq hK ω, StieltjesFunction.measure_Iic _ (l := 1), stieltjes_coe hK ω t]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
  rw [stieltjes_coe hK ω s, F_neg ω hs]

end Ctrl

section VRA

lemma wcomp_meas (w : ℝ → Fin 2 → ℝ) (hw : ∀ j, ContinuousOn (fun y => w y j) (Ici 0))
    {f : Ω → ℝ} {e : Ω → Fin 2} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (he : Measurable e) :
    Measurable fun ω => w (f ω) (e ω) := by
  have h1 : Measurable (fun p : Fin 2 × ℝ => w (max p.2 0) p.1) := by
    refine measurable_from_prod_countable_right (fun j => ?_)
    exact ((hw j).comp_continuous (continuous_id.max continuous_const)
      (fun y => le_max_right y 0)).measurable
  have e1 : (fun ω => w (f ω) (e ω)) =
      (fun p : Fin 2 × ℝ => w (max p.2 0) p.1) ∘ (fun ω => (e ω, f ω)) := by
    funext ω; simp [max_eq_left (hf0 ω)]
  rw [e1]; exact h1.comp (he.prodMk hf)

lemma F_meas {K : ℝ≥0 → Ω → ℝ} (hK : ∀ t, Measurable (K t)) (t : ℝ) :
    Measurable fun ω => F K ω t := by
  unfold F MFIrrev.Equilibrium.ext
  by_cases ht : t < 0
  · simp only [ht, if_true]; exact measurable_const
  · simp only [ht, if_false]; exact (hK _).exp

lemma circT_meas {S : Setting Ω} {K : ℝ≥0 → Ω → ℝ} (hK : IsControl S K)
    (f : Ω × ℝ → ℝ≥0∞) (hf : Measurable f) (T : ℝ) :
    Measurable fun ω => ∫⁻ t in Icc (0 : ℝ) T, f (ω, t) ∂(MFIrrev.Equilibrium.expMeasure K ω) := by
  have hKm : ∀ t, Measurable (K t) := fun t => (hK.1 t).mono (S.ℱ.le t) le_rfl
  have hms_eq : ∀ ω, MFIrrev.Equilibrium.expMeasure K ω (Iic T) = ENNReal.ofReal (F K ω T - 1) :=
    fun ω => expMeasure_Iic hK ω T
  have hms_fin : ∀ ω, MFIrrev.Equilibrium.expMeasure K ω (Iic T) ≠ ⊤ := fun ω => by
    rw [hms_eq]; exact ENNReal.ofReal_ne_top
  have hms_m : Measurable fun ω => MFIrrev.Equilibrium.expMeasure K ω (Iic T) := by
    simp_rw [hms_eq]; exact ((F_meas hKm T).sub_const 1).ennreal_ofReal
  let ν : Ω → Measure ℝ := fun ω =>
    (1 + MFIrrev.Equilibrium.expMeasure K ω (Iic T))⁻¹ • (MFIrrev.Equilibrium.expMeasure K ω).restrict (Iic T)
  have hν_apply : ∀ ω (s : Set ℝ), ν ω s = (1 + MFIrrev.Equilibrium.expMeasure K ω (Iic T))⁻¹ *
      (MFIrrev.Equilibrium.expMeasure K ω).restrict (Iic T) s := fun ω s => by
    simp only [ν, Measure.smul_apply, smul_eq_mul]
  have hν_univ : ∀ ω, ν ω univ ≤ 1 := fun ω => by
    rw [hν_apply, Measure.restrict_apply_univ]
    rw [ENNReal.inv_mul_le_iff (by simp) (by simp [hms_fin ω])]
    simp
  haveI hνfin : ∀ ω, IsFiniteMeasure (ν ω) := fun ω =>
    ⟨(hν_univ ω).trans_lt ENNReal.one_lt_top⟩
  have hνm : Measurable ν := by
    refine Measurable.measure_of_isPiSystem (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic ?_ ?_
    · rintro s ⟨u, rfl⟩
      simp_rw [hν_apply, Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic]
      refine ((measurable_const.add hms_m).inv).mul ?_
      simp_rw [expMeasure_Iic hK]
      exact ((F_meas hKm _).sub_const 1).ennreal_ofReal
    · simp_rw [hν_apply, Measure.restrict_apply_univ]
      exact ((measurable_const.add hms_m).inv).mul hms_m
  let κ : ProbabilityTheory.Kernel Ω ℝ := ⟨ν, hνm⟩
  haveI : ProbabilityTheory.IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun ω => hν_univ ω⟩⟩
  have hint : Measurable fun ω => ∫⁻ t, (Icc (0 : ℝ) T).indicator (fun t => f (ω, t)) t ∂κ ω := by
    refine Measurable.lintegral_kernel_prod_right (f := fun ω t =>
      (Icc (0 : ℝ) T).indicator (fun t => f (ω, t)) t) ?_
    have : Function.uncurry (fun ω t => (Icc (0 : ℝ) T).indicator (fun t => f (ω, t)) t) =
        fun p : Ω × ℝ => if p.2 ∈ Icc (0 : ℝ) T then f p else 0 := by
      funext p; simp [Function.uncurry, Set.indicator_apply]
    rw [this]
    exact Measurable.ite (measurableSet_Icc.preimage measurable_snd) hf measurable_const
  have heq : ∀ ω, ∫⁻ t in Icc (0 : ℝ) T, f (ω, t) ∂(MFIrrev.Equilibrium.expMeasure K ω) =
      (1 + MFIrrev.Equilibrium.expMeasure K ω (Iic T)) *
        ∫⁻ t, (Icc (0 : ℝ) T).indicator (fun t => f (ω, t)) t ∂κ ω := by
    intro ω
    show _ = _ * ∫⁻ t, (Icc (0 : ℝ) T).indicator (fun t => f (ω, t)) t ∂ν ω
    simp only [ν]
    rw [lintegral_smul_measure, lintegral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.2 Icc_subset_Iic_self, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp [hms_fin ω]), one_mul]
  simp_rw [heq]
  exact (measurable_const.add hms_m).mul hint

end VRA
section CB

end CB
section CB2

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma F_coe {I : ℝ≥0 → Ω → ℝ} (ω : Ω) (t : ℝ≥0) : F I ω (t : ℝ) = Real.exp (I t ω) := by
  simp [F, MFIrrev.Equilibrium.ext]

lemma mu_Ioc {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (ω : Ω) (a b : ℝ) :
    expMeasure I ω (Ioc a b) = ENNReal.ofReal (F I ω b - F I ω a) := by
  rw [expMeasure_eq hI ω, StieltjesFunction.measure_Ioc, stieltjes_coe hI ω, stieltjes_coe hI ω]

end CB2
section CB3

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

end CB3

section CB4

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

end CB4

section CB5

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

end CB5

section RIE

lemma floor_cell (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) (t : ℝ) (ht0 : 0 ≤ t) (k : ℕ) :
    t ∈ Ico (T * k / N) (T * (k + 1) / N) ↔ ⌊t * N / T⌋₊ = k := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rintro ⟨h1, h2⟩
    rw [div_le_iff₀ hNr] at h1; rw [lt_div_iff₀ hNr] at h2
    constructor
    · rw [le_div_iff₀ hT]; linarith
    · rw [div_lt_iff₀ hT]; linarith
  · rintro ⟨h1, h2⟩
    rw [le_div_iff₀ hT] at h1; rw [div_lt_iff₀ hT] at h2
    constructor
    · rw [div_le_iff₀ hNr]; linarith
    · rw [lt_div_iff₀ hNr]; linarith

/-- left-endpoint step function of `f` on the grid `kT/N` -/
noncomputable def stepf (T : ℝ) (f : ℝ → ℝ≥0∞) (N : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range N, (Ico (T * k / N) (T * (k + 1) / N)).indicator (fun _ => f (T * k / N)) t

lemma stepf_meas (T : ℝ) (f : ℝ → ℝ≥0∞) (N : ℕ) : Measurable (stepf T f N) :=
  Finset.measurable_sum _ fun k _ => measurable_const.indicator measurableSet_Ico

lemma stepf_lintegral (T : ℝ) (hT : 0 ≤ T) (f : ℝ → ℝ≥0∞) (N : ℕ) :
    ∫⁻ t, stepf T f N t = ∑ k ∈ Finset.range N, ENNReal.ofReal (T / N) * f (T * k / N) := by
  unfold stepf
  rw [lintegral_finset_sum _ fun k _ => measurable_const.indicator measurableSet_Ico]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, mul_comm]
  congr 2; ring

lemma stepf_eq (T : ℝ) (hT : 0 < T) (f : ℝ → ℝ≥0∞) (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : t ∈ Ico 0 T) :
    stepf T f N t = f (T * ⌊t * N / T⌋₊ / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : ⌊t * N / T⌋₊ < N := by
    rw [Nat.floor_lt (by have := ht.1; positivity), div_lt_iff₀ hT]
    nlinarith [ht.2]
  unfold stepf
  rw [Finset.sum_eq_single ⌊t * N / T⌋₊]
  · rw [indicator_of_mem ((floor_cell T hT N hN t ht.1 _).2 rfl)]
  · intro k _ hne
    rw [indicator_of_notMem]
    intro hm
    exact hne ((floor_cell T hT N hN t ht.1 k).1 hm).symm
  · intro h; exact absurd (Finset.mem_range.2 hk) h

lemma stepf_tendsto (T : ℝ) (hT : 0 < T) (f : ℝ → ℝ≥0∞) (t : ℝ) (ht : t ∈ Ico 0 T)
    (hc : ContinuousWithinAt f (Iic t) t) :
    Tendsto (fun N => stepf T f N t) atTop (𝓝 (f t)) := by
  have hs : Tendsto (fun N : ℕ => T * ⌊t * N / T⌋₊ / N) atTop (𝓝[≤] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hup : ∀ N : ℕ, 0 < N → T * ⌊t * N / T⌋₊ / N ≤ t := fun N hN => by
        have hNr : (0 : ℝ) < N := by exact_mod_cast hN
        rw [div_le_iff₀ hNr]
        have := Nat.floor_le (show 0 ≤ t * N / T by have := ht.1; positivity)
        rw [le_div_iff₀ hT] at this; linarith
      have hlo : ∀ N : ℕ, 0 < N → t - T / N ≤ T * ⌊t * N / T⌋₊ / N := fun N hN => by
        have hNr : (0 : ℝ) < N := by exact_mod_cast hN
        have := Nat.lt_floor_add_one (t * N / T)
        rw [div_lt_iff₀ hT] at this
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNr]; nlinarith
      have h1 : Tendsto (fun N : ℕ => t - T / N) atTop (𝓝 t) := by
        have := (tendsto_const_div_atTop_nhds_zero_nat T)
        simpa using (tendsto_const_nhds (x := t)).sub this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with N hN using hlo N hN
      · filter_upwards [eventually_gt_atTop 0] with N hN using hup N hN
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      show T * ⌊t * N / T⌋₊ / N ≤ t
      rw [div_le_iff₀ hNr]
      have := Nat.floor_le (show 0 ≤ t * N / T by have := ht.1; positivity)
      rw [le_div_iff₀ hT] at this; linarith
  have := hc.tendsto.comp hs
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (stepf_eq T hT f N hN t ht).symm

lemma riemann_fatou (T : ℝ) (hT : 0 < T) (f : ℝ → ℝ≥0∞)
    (hf : ∀ᵐ t ∂(volume.restrict (Ico 0 T)), ContinuousWithinAt f (Iic t) t) :
    ∫⁻ t in Ico 0 T, f t ≤
      liminf (fun N : ℕ => ∑ k ∈ Finset.range N, ENNReal.ofReal (T / N) * f (T * k / N)) atTop := by
  have h1 : ∫⁻ t in Ico 0 T, f t ≤ ∫⁻ t in Ico 0 T, liminf (fun N => stepf T f N t) atTop := by
    refine lintegral_mono_ae ?_
    have hm : ∀ᵐ t ∂(volume.restrict (Ico 0 T)), t ∈ Ico 0 T := ae_restrict_mem measurableSet_Ico
    filter_upwards [hf, hm] with t ht htm
    exact le_of_eq (stepf_tendsto T hT f t htm ht).liminf_eq.symm
  refine h1.trans ((lintegral_liminf_le' fun N => (stepf_meas T f N).aemeasurable).trans ?_)
  refine liminf_le_liminf (Eventually.of_forall fun N => ?_)
  rw [← stepf_lintegral T hT.le f N]
  exact setLIntegral_le_lintegral _ _

lemma rc_left_countable (e : ℝ → Fin 2)
    (hrc : ∀ t, ∃ r : ℝ, 0 < r ∧ ∀ s, t ≤ s → s < t + r → e s = e t) :
    {t | ¬ ∃ r : ℝ, 0 < r ∧ ∀ s, t - r < s → s ≤ t → e s = e t}.Countable := by
  choose r hr0 hr using hrc
  have hq : ∀ t : ℝ, ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + r t := fun t => exists_rat_btwn (lt_add_of_pos_right t (hr0 t))
  choose q hq1 hq2 using hq
  refine Set.MapsTo.countable_of_injOn (f := q) (Set.mapsTo_univ _ _) ?_ Set.countable_univ
  intro t ht t' ht' heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · apply ht'
    refine ⟨t' - t, by linarith, fun s hs1 hs2 => ?_⟩
    have h1 : t' < t + r t := by have := hq1 t'; rw [← heq] at this; linarith [hq2 t]
    rw [hr t s (by linarith) (by linarith), hr t t' hlt.le h1]
  · apply ht
    refine ⟨t - t', by linarith, fun s hs1 hs2 => ?_⟩
    have h1 : t < t' + r t' := by have := hq1 t; rw [heq] at this; linarith [hq2 t']
    rw [hr t' s (by linarith) (by linarith), hr t' t hlt.le h1]

end RIE

section RIE2

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma eps_rc_real (hR : Reg S) (ω : Ω) : ∀ t : ℝ, ∃ r : ℝ, 0 < r ∧
    ∀ s, t ≤ s → s < t + r → S.ε s.toNNReal ω = S.ε t.toNNReal ω := by
  intro t
  by_cases ht : t < 0
  · refine ⟨-t, by linarith, fun s hs1 hs2 => ?_⟩
    have : s < 0 := by linarith
    rw [Real.toNNReal_of_nonpos this.le, Real.toNNReal_of_nonpos ht.le]
  · push Not at ht
    obtain ⟨h, hh0, hh⟩ := hR.rc ω t.toNNReal
    refine ⟨h, by exact_mod_cast hh0, fun s hs1 hs2 => hh _ (Real.toNNReal_le_toNNReal hs1) ?_⟩
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith), NNReal.coe_add,
      Real.coe_toNNReal _ ht]
    exact hs2

lemma X_cwa (hR : Reg S) {I : ℝ≥0 → Ω → ℝ} (x : ℝ) (ω : Ω) (t : ℝ)
    (hJ : ContinuousWithinAt (fun s : ℝ => I s.toNNReal ω) (univ ∩ Iio t) t) :
    ContinuousWithinAt (fun s : ℝ => X m S x I s.toNNReal ω) (Iic t) t := by
  have hJ' : ContinuousWithinAt (fun s : ℝ => I s.toNNReal ω) (Iic t) t := by
    rw [univ_inter] at hJ
    rw [← Iio_insert]; exact hJ.insert
  unfold X
  have h1 : Continuous fun s : ℝ => ((s.toNNReal : ℝ≥0) : ℝ) := continuous_real_toNNReal.subtype_val
  have h2 := (sigSqInt_cont m hR ω).comp continuous_real_toNNReal
  have h3 := (hR.Mcont ω).comp continuous_real_toNNReal
  refine continuousWithinAt_const.mul (Real.continuous_exp.continuousAt.comp_continuousWithinAt ?_)
  refine ((((continuous_const.mul h1).add (h2.div_const 2)).neg.add h3).continuousWithinAt).add hJ'

lemma f_cwa (hR : Reg S) {I : ℝ≥0 → Ω → ℝ} (x : ℝ) (c : Fin 2 → ℝ) (ω : Ω) (t : ℝ)
    (hD : ∃ r : ℝ, 0 < r ∧ ∀ s, t - r < s → s ≤ t → S.ε s.toNNReal ω = S.ε t.toNNReal ω)
    (hJ : ContinuousWithinAt (fun s : ℝ => I s.toNNReal ω) (univ ∩ Iio t) t) :
    ContinuousWithinAt (fun s : ℝ => ENNReal.ofReal (Real.exp (-m.ρ * s) * c (S.ε s.toNNReal ω) *
      X m S x I s.toNNReal ω)) (Iic t) t := by
  obtain ⟨r, hr0, hr⟩ := hD
  have hc : ContinuousWithinAt (fun s : ℝ => c (S.ε s.toNNReal ω)) (Iic t) t := by
    refine (continuousWithinAt_const (b := c (S.ε t.toNNReal ω))).congr_of_eventuallyEq ?_ rfl
    have : Ioc (t - r) t ∈ 𝓝[≤] t := Ioc_mem_nhdsLE (by linarith)
    filter_upwards [this] with s hs
    rw [hr s hs.1 hs.2]
  refine ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt ?_
  exact (((by fun_prop : Continuous fun s : ℝ => Real.exp (-m.ρ * s)).continuousWithinAt).mul hc).mul
    (X_cwa m hR x ω t hJ)

lemma path_ae (hR : Reg S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ) (c : Fin 2 → ℝ)
    (ω : Ω) (T : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Ico 0 T)), ContinuousWithinAt (fun s : ℝ => ENNReal.ofReal
      (Real.exp (-m.ρ * s) * c (S.ε s.toNNReal ω) * X m S x I s.toNNReal ω)) (Iic t) t := by
  have hDc := rc_left_countable (fun s : ℝ => S.ε s.toNNReal ω) (eps_rc_real hR ω)
  have hmono : MonotoneOn (fun s : ℝ => I s.toNNReal ω) univ := fun a _ b _ hab =>
    hI.2.2.1 ω (Real.toNNReal_le_toNNReal hab)
  have hJc := hmono.countable_not_continuousWithinAt_Iio
  have hbad : ∀ᵐ t ∂volume, t ∉ ({t | ¬ ∃ r : ℝ, 0 < r ∧ ∀ s, t - r < s → s ≤ t →
      S.ε s.toNNReal ω = S.ε t.toNNReal ω} ∪
      {t ∈ univ | ¬ContinuousWithinAt (fun s : ℝ => I s.toNNReal ω) (univ ∩ Iio t) t}) :=
    (hDc.union hJc).measure_zero volume |> measure_eq_zero_iff_ae_notMem.1
  filter_upwards [ae_restrict_of_ae hbad] with t ht
  simp only [mem_union, mem_ofPred_eq, mem_univ, true_and, not_or, not_not] at ht
  exact f_cwa m hR x c ω t ht.1 ht.2

end RIE2


section XR

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma X_jmeas (hR : Reg S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ) :
    Measurable (fun p : ℝ × Ω => X m S x I p.1.toNNReal p.2) := by
  have hY : Measurable (fun p : ℝ × Ω => Y m S x p.1.toNNReal p.2) :=
    (Y_meas m hR x).comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hIm : Measurable (fun p : ℝ × Ω => I p.1.toNNReal p.2) :=
    ctrl_meas I (fun t => (hI.1 t).mono (S.ℱ.le t) le_rfl) hI.2.2.2
  have : (fun p : ℝ × Ω => X m S x I p.1.toNNReal p.2) =
      fun p => Y m S x p.1.toNNReal p.2 * Real.exp (I p.1.toNNReal p.2) := by
    funext p; exact X_eq m x I _ _
  rw [this]; exact hY.mul (Real.measurable_exp.comp hIm)

lemma xr_pt (hS : IsSetting m P S) (hδ : 0 ≤ m.δ) (hρ : 0 ≤ m.ρ) {I : ℝ≥0 → Ω → ℝ}
    (hI : IsControl S I) (x : ℝ) (V : Ω → ℝ) (hVm : Measurable[S.ℱ 0] V) (hV0 : ∀ ω, 0 ≤ V ω)
    (h s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (hth : t ≤ s + h) :
    ∫⁻ ω, ENNReal.ofReal (V ω) * ENNReal.ofReal (Real.exp (-m.ρ * s) * X m S x I s.toNNReal ω ^ 2) ∂P
      ≤ ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * h)) *
        ∫⁻ ω, ENNReal.ofReal (V ω) * ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2) ∂P := by
  have ht : 0 ≤ t := hs.trans hst
  have key := x2_comp m hS x I hI.1 hI.2.2.1 s.toNNReal (t - s).toNNReal V
    ((hVm.mono (S.ℱ.mono (zero_le)) le_rfl)) hV0
  have hsum : s.toNNReal + (t - s).toNNReal = t.toNNReal := by
    rw [← Real.toNNReal_add hs (by linarith)]; congr 1; ring
  rw [hsum] at key
  have e1 : ∀ (r : ℝ) (u : ℝ≥0) , (fun ω => ENNReal.ofReal (V ω) *
      ENNReal.ofReal (Real.exp (-m.ρ * r) * X m S x I u ω ^ 2)) =
      fun ω => ENNReal.ofReal (Real.exp (-m.ρ * r)) * ENNReal.ofReal (V ω * X m S x I u ω ^ 2) := by
    intro r u; funext ω
    rw [← ENNReal.ofReal_mul (hV0 ω), ← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
  rw [e1, e1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (Real.exp (-m.ρ * s)) * ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I s.toNNReal ω ^ 2) ∂P
      ≤ ENNReal.ofReal (Real.exp (-m.ρ * s)) * (ENNReal.ofReal (Real.exp (2 * (m.δ * ((t - s).toNNReal : ℝ)))) *
          ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I t.toNNReal ω ^ 2) ∂P) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-m.ρ * s) * Real.exp (2 * (m.δ * ((t - s).toNNReal : ℝ)))) *
          ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I t.toNNReal ω ^ 2) ∂P := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    _ ≤ ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * h) * Real.exp (-m.ρ * t)) *
          ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I t.toNNReal ω ^ 2) ∂P := by
        gcongr ENNReal.ofReal ?_ * _
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.coe_toNNReal _ (by linarith)]
        nlinarith
    _ = _ := by rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

end XR
section TL

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

end TL
section VD

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma X_zero (hS : IsSetting m P S) (x : ℝ) (I : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    X m S x I 0 ω = x * Real.exp (I 0 ω) := by
  unfold X; rw [sig_zero, hS.2.2.2.2.2.2.2.2.2 ω]; simp

lemma ind_meas (hR : Reg S) (i : Fin 2) :
    Measurable[S.ℱ 0] (fun ω => if S.ε 0 ω = i then (1 : ℝ) else 0) :=
  (Measurable.of_discrete (f := fun j : Fin 2 => if j = i then (1 : ℝ) else 0)).comp (hR.adapt 0)

lemma ind_nn (i : Fin 2) (ω : Ω) : 0 ≤ (if S.ε 0 ω = i then (1 : ℝ) else 0) := by
  split_ifs <;> norm_num

lemma ind_le (i : Fin 2) (ω : Ω) : (if S.ε 0 ω = i then (1 : ℝ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

lemma int_X1 [IsProbabilityMeasure P] (i : Fin 2) (f : Ω → ℝ) (hf : Measurable f)
    (h2 : Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) * f ω ^ 2) P)
    (hR : Reg S) :
    Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) * f ω) P := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h2)
    (((ind_meas hR i).mono (S.ℱ.le 0) le_rfl).mul hf).aestronglyMeasurable ?_
  refine Eventually.of_forall fun ω => ?_
  have h0 := ind_nn (S := S) i ω; have h1 := ind_le (S := S) i ω
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  have : |f ω| ≤ 1 + f ω ^ 2 := by nlinarith [abs_nonneg (f ω), sq_abs (f ω)]
  by_cases hi : S.ε 0 ω = i <;> simp only [hi, if_true, if_false] <;> nlinarith [abs_nonneg (f ω)]

lemma int_w [IsProbabilityMeasure P] (i : Fin 2) (w : ℝ → Fin 2 → ℝ)
    (hwc : ∀ j, ContinuousOn (fun y => w y j) (Ici 0)) (K : ℝ) (hK : 0 < K)
    (hwK : ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (f : Ω → ℝ) (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (e : Ω → Fin 2) (he : Measurable e) (a : ℝ)
    (h2 : Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) * f ω ^ 2) P) (hR : Reg S) :
    Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) * (a * w (f ω) (e ω))) P := by
  refine Integrable.mono' (((integrable_const (1 : ℝ)).add h2).const_mul (|a| * K))
    (((ind_meas hR i).mono (S.ℱ.le 0) le_rfl).mul
      (measurable_const.mul (wcomp_meas w hwc hf hf0 he))).aestronglyMeasurable ?_
  refine Eventually.of_forall fun ω => ?_
  have h0 := ind_nn (S := S) i ω; have h1 := ind_le (S := S) i ω
  have hw := hwK (e ω) (f ω) (hf0 ω)
  rw [abs_of_nonneg (hf0 ω)] at hw
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0]
  have ha := abs_nonneg a
  have hb := abs_nonneg (w (f ω) (e ω))
  calc (if S.ε 0 ω = i then (1 : ℝ) else 0) * (|a| * |w (f ω) (e ω)|)
      ≤ (if S.ε 0 ω = i then (1 : ℝ) else 0) * (|a| * (K * (1 + f ω ^ 2))) := by gcongr
    _ ≤ |a| * K * (1 + (if S.ε 0 ω = i then (1 : ℝ) else 0) * f ω ^ 2) := by
        have : 0 ≤ |a| * K := by positivity
        nlinarith [sq_nonneg (f ω)]


end VD
section FIN1

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma ind_eq_indicator (i : Fin 2) :
    (fun ω => if S.ε 0 ω = i then (1 : ℝ) else 0) = (S.ε 0 ⁻¹' {i}).indicator 1 := by
  funext ω; simp [Set.indicator]

lemma ind_int_eq' (hR : Reg S) (i : Fin 2) :
    ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) ∂P = (P (S.ε 0 ⁻¹' {i})).toReal := by
  rw [ind_eq_indicator, integral_indicator_one (((hR.adapt 0).mono (S.ℱ.le 0) le_rfl)
    (measurableSet_singleton i)), measureReal_def]

lemma lint_cond (hS : IsSetting m P S) (i : Fin 2) (g : Ω → ℝ≥0∞) :
    ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) * g ω ∂P =
      P (S.ε 0 ⁻¹' {i}) * ∫⁻ ω, g ω ∂(Pcond P S i) := by
  have hR := reg_of m P S hS
  have := hS.1
  have hB : MeasurableSet (S.ε 0 ⁻¹' {i}) :=
    ((hR.adapt 0).mono (S.ℱ.le 0) le_rfl) (measurableSet_singleton i)
  have h0 : P (S.ε 0 ⁻¹' {i}) ≠ 0 := (hS.2.2.2.2.1 i).ne'
  have htop : P (S.ε 0 ⁻¹' {i}) ≠ ⊤ := measure_ne_top _ _
  unfold Pcond
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 htop, one_mul, ← lintegral_indicator hB]
  congr 1; funext ω
  by_cases hi : S.ε 0 ω = i
  · simp [hi, Set.indicator]
  · simp [hi, Set.indicator]

lemma int_cond (hS : IsSetting m P S) (i : Fin 2) (F : Ω → ℝ) :
    ∫ ω, F ω ∂(Pcond P S i) =
      ((P (S.ε 0 ⁻¹' {i})).toReal)⁻¹ * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * F ω ∂P := by
  have hR := reg_of m P S hS
  have hB : MeasurableSet (S.ε 0 ⁻¹' {i}) :=
    ((hR.adapt 0).mono (S.ℱ.le 0) le_rfl) (measurableSet_singleton i)
  unfold Pcond
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← integral_indicator hB]
  congr 2; funext ω
  by_cases hi : S.ε 0 ω = i
  · simp [hi, Set.indicator]
  · simp [hi, Set.indicator]

lemma adm_parts (hS : IsSetting m P S) (x : ℝ) (i : Fin 2) (I : ℝ≥0 → Ω → ℝ)
    (hI : IsAdmissible m P S x i I) :
    ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)) ∂P ≠ ⊤ ∧
    ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) * circInt m S x I m.ρ ω ∂P ≠ ⊤ := by
  have := hS.1
  have h3 := hI.2.2
  have htop : P (S.ε 0 ⁻¹' {i}) ≠ ⊤ := measure_ne_top _ _
  rw [lint_cond m hS i, lint_cond m hS i]
  constructor
  · refine ENNReal.mul_ne_top htop (ne_top_of_le_ne_top h3.ne (lintegral_mono fun ω => ?_))
    exact le_self_add
  · refine ENNReal.mul_ne_top htop (ne_top_of_le_ne_top h3.ne (lintegral_mono fun ω => ?_))
    exact le_add_self

lemma adm_x2 (hS : IsSetting m P S) (hδ : 0 ≤ m.δ) (hρ : 0 ≤ m.ρ) (x : ℝ) (i : Fin 2)
    (I : ℝ≥0 → Ω → ℝ) (hI : IsAdmissible m P S x i I) (s : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal ((if S.ε 0 ω = i then (1 : ℝ) else 0) * X m S x I s ω ^ 2) ∂P ≠ ⊤ := by
  have hR := reg_of m P S hS
  have := hS.1
  have hIc := hI.1
  have hXj := X_jmeas m hR hIc x
  set f : ℝ → ℝ≥0∞ := fun t => ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
    ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2) ∂P with hf
  have hG : Measurable (fun p : ℝ × Ω => ENNReal.ofReal (if S.ε 0 p.2 = i then (1 : ℝ) else 0) *
      ENNReal.ofReal (Real.exp (-m.ρ * p.1) * X m S x I p.1.toNNReal p.2 ^ 2)) := by
    refine ((((ind_meas hR i).mono (S.ℱ.le 0) le_rfl).comp measurable_snd).ennreal_ofReal).mul ?_
    exact ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      (hXj.pow_const 2)).ennreal_ofReal
  have hpt : ∀ t ∈ Icc (s : ℝ) (s + 1), f s ≤ ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * 1)) * f t :=
    fun t ht => by
      have := xr_pt m hS hδ hρ hIc x (fun ω => if S.ε 0 ω = i then (1 : ℝ) else 0) (ind_meas hR i)
        (ind_nn i) 1 s t s.2 ht.1 ht.2
      simpa [hf] using this
  have hfs : f s ≤ ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * 1)) *
      ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)) ∂P := by
    calc f s = ∫⁻ t in Icc (s : ℝ) (s + 1), f s := by
          rw [setLIntegral_const, Real.volume_Icc]; simp
      _ ≤ ∫⁻ t in Icc (s : ℝ) (s + 1), ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * 1)) * f t :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ ≤ ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * 1)) * f t :=
          lintegral_mono_set (Icc_subset_Ici_iff (by linarith) |>.2 s.2)
      _ = ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * 1)) * ∫⁻ t in Ici (0 : ℝ), f t := by
          rw [lintegral_const_mul]; exact Measurable.lintegral_prod_right' hG
      _ = _ := by
          congr 1
          rw [hf, lintegral_lintegral_swap hG.aemeasurable]
          refine lintegral_congr fun ω => ?_
          rw [lintegral_const_mul]
          exact (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
            ((hXj.comp (measurable_id.prodMk measurable_const)).pow_const 2)).ennreal_ofReal)
  have hfin : f s ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (adm_parts m hS x i I hI).1) hfs
  have e1 : f s = ENNReal.ofReal (Real.exp (-m.ρ * s)) *
      ∫⁻ ω, ENNReal.ofReal ((if S.ε 0 ω = i then (1 : ℝ) else 0) * X m S x I s ω ^ 2) ∂P := by
    rw [hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.ofReal_mul (ind_nn i ω), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp only [Real.toNNReal_coe]; congr 1; ring
  rw [e1] at hfin
  intro hA
  rw [hA, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'] at hfin
  exact hfin rfl

end FIN1
section FIN2

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma X_bdd (hR : Reg S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ) (ω : Ω) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) T, |X m S x I t.toNNReal ω| ≤ M := by
  have hc : Continuous fun t : ℝ => Y m S x t.toNNReal ω :=
    (Y_cont m hR x ω).comp continuous_real_toNNReal
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0 * Real.exp (I T.toNNReal ω), by positivity, fun t ht => ?_⟩
  rw [X_eq, abs_mul, Real.abs_exp]
  have h1 : |Y m S x t.toNNReal ω| ≤ max C 0 := le_trans (by simpa using hC t ht) (le_max_left _ _)
  have h2 : Real.exp (I t.toNNReal ω) ≤ Real.exp (I T.toNNReal ω) :=
    Real.exp_le_exp.2 (hI.2.2.1 ω (Real.toNNReal_le_toNNReal ht.2))
  have := Real.exp_pos (I t.toNNReal ω)
  calc |Y m S x t.toNNReal ω| * Real.exp (I t.toNNReal ω) ≤ max C 0 * Real.exp (I t.toNNReal ω) := by
        gcongr
    _ ≤ _ := by gcongr

lemma X_tmeas (hR : Reg S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ) (ω : Ω) :
    Measurable fun t : ℝ => X m S x I t.toNNReal ω :=
  (X_jmeas m hR hI x).comp (measurable_id.prodMk measurable_const)

lemma eps_tmeas (hR : Reg S) (g : Fin 2 → ℝ) (ω : Ω) :
    Measurable fun t : ℝ => g (S.ε t.toNNReal ω) :=
  (epsG_meas S hR.adapt hR.rc g).comp (measurable_id.prodMk measurable_const)

lemma F2_path (hR : Reg S) (hρ : 0 ≤ m.ρ) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ)
    (hx : 0 ≤ x) (Q : Fin 2 → ℝ) (hη : ∀ j, 0 ≤ eta m Q j) (ω : Ω) (T : ℝ) :
    (∫ t in Icc (0 : ℝ) T, Real.exp (-m.ρ * t) *
        (eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω - m.c * X m S x I t.toNNReal ω ^ 2)) =
      (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) * eta m Q (S.ε t.toNNReal ω) *
        X m S x I t.toNNReal ω)).toReal
      - m.c * (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        X m S x I t.toNNReal ω ^ 2)).toReal ∧
    (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) * eta m Q (S.ε t.toNNReal ω) *
        X m S x I t.toNNReal ω)) ≠ ⊤ ∧
    (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)) ≠ ⊤ := by
  obtain ⟨M, hM0, hM⟩ := X_bdd m hR hI x ω T
  have hXm := X_tmeas m hR hI x ω
  have hεm := eps_tmeas hR (eta m Q) ω
  set E : ℝ := |eta m Q 0| + |eta m Q 1|
  have hX0 : ∀ t : ℝ, 0 ≤ X m S x I t.toNNReal ω := fun t => by unfold X; positivity
  have he1 : ∀ t ∈ Icc (0 : ℝ) T, Real.exp (-m.ρ * t) ≤ 1 := fun t ht => by
    rw [Real.exp_le_one_iff]; nlinarith [ht.1]
  set a : ℝ → ℝ := fun t => Real.exp (-m.ρ * t) * eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω
  set b : ℝ → ℝ := fun t => Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2
  have ham : Measurable a := ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hεm).mul hXm
  have hbm : Measurable b := (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul (hXm.pow_const 2)
  have hia : IntegrableOn a (Icc 0 T) := by
    refine Measure.integrableOn_of_bounded (M := E * M) (by simp) ham.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht => ?_
    simp only [a, Real.norm_eq_abs, abs_mul, Real.abs_exp]
    have h1 := he1 t ht; have h2 := hM t ht; have h3 := epsG_bdd (eta m Q) (S.ε t.toNNReal ω)
    have := Real.exp_pos (-m.ρ * t)
    calc Real.exp (-m.ρ * t) * |eta m Q (S.ε t.toNNReal ω)| * |X m S x I t.toNNReal ω|
        ≤ 1 * E * M := by gcongr
      _ = E * M := by ring
  have hib : IntegrableOn b (Icc 0 T) := by
    refine Measure.integrableOn_of_bounded (M := M ^ 2) (by simp) hbm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht => ?_
    simp only [b, Real.norm_eq_abs, abs_mul, Real.abs_exp]
    have h1 := he1 t ht; have h2 := hM t ht
    have := Real.exp_pos (-m.ρ * t)
    rw [abs_pow]
    calc Real.exp (-m.ρ * t) * |X m S x I t.toNNReal ω| ^ 2 ≤ 1 * M ^ 2 := by gcongr
      _ = M ^ 2 := one_mul _
  have ha0 : ∀ t, 0 ≤ a t := fun t => by
    simp only [a]; have := hη (S.ε t.toNNReal ω); have := hX0 t; positivity
  have hb0 : ∀ t, 0 ≤ b t := fun t => by simp only [b]; positivity
  have hia' : IntegrableOn a (Ico 0 T) := hia.mono_set Ico_subset_Icc_self
  have hib' : IntegrableOn b (Ico 0 T) := hib.mono_set Ico_subset_Icc_self
  have la := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall ha0) hia'.aestronglyMeasurable
  have lb := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hb0) hib'.aestronglyMeasurable
  refine ⟨?_, ?_, ?_⟩
  · have e1 : (fun t => Real.exp (-m.ρ * t) * (eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω -
        m.c * X m S x I t.toNNReal ω ^ 2)) = fun t => a t - m.c * b t := by
      funext t; simp only [a, b]; ring
    rw [e1, integral_Icc_eq_integral_Ico, integral_sub hia' (hib'.const_mul _), integral_const_mul,
      la, lb]
  · exact (hia'.lintegral_lt_top).ne
  · exact (hib'.lintegral_lt_top).ne

end FIN2
section FIN3

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma Y_zero' (hS : IsSetting m P S) (x : ℝ) (ω : Ω) : Y m S x 0 ω = x := by
  unfold Y; rw [sig_zero, hS.2.2.2.2.2.2.2.2.2 ω]; simp

lemma expMeasure_zero {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (ω : Ω) :
    expMeasure I ω {0} = ENNReal.ofReal (Real.exp (I 0 ω) - 1) := by
  rw [expMeasure_eq hI ω, StieltjesFunction.measure_singleton, stieltjes_coe hI ω 0]
  have hl : Function.leftLim (F_mono hI ω).stieltjesFunction 0 = 1 := by
    apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [stieltjes_coe hI ω t, F_neg ω ht]
  rw [hl]; congr 2
  simp [F, MFIrrev.Equilibrium.ext]

lemma F3_path (hS : IsSetting m P S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ) (hx : 0 ≤ x)
    (hρ : 0 ≤ m.ρ) (ω : Ω) (T : ℝ) (hT : 0 ≤ T) :
    (∫⁻ t in Icc (0 : ℝ) T, ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω)
        ∂(expMeasure I ω)) =
      ENNReal.ofReal (x * (Real.exp (I 0 ω) - 1)) +
        ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω)
          ∂(expMeasure I ω) ∧
    (∫⁻ t in Icc (0 : ℝ) T, ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω)
        ∂(expMeasure I ω)) ≠ ⊤ := by
  have hR := reg_of m P S hS
  constructor
  · rw [← Ioc_insert_left hT, lintegral_insert (fun h => lt_irrefl _ h.1), expMeasure_zero hI ω]
    congr 1
    rw [Real.toNNReal_zero, Y_zero' m hS, mul_zero, Real.exp_zero, one_mul,
      ← ENNReal.ofReal_mul hx]
  · have hc : Continuous fun t : ℝ => Y m S x t.toNNReal ω :=
      (Y_cont m hR x ω).comp continuous_real_toNNReal
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ne_top_of_le_ne_top (b := ∫⁻ t in Icc (0 : ℝ) T, ENNReal.ofReal C ∂(expMeasure I ω)) ?_
      (setLIntegral_mono' measurableSet_Icc fun t ht => ?_)
    · rw [setLIntegral_const]
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ?_ (measure_mono Icc_subset_Iic_self))
      rw [expMeasure_Iic hI ω]; exact ENNReal.ofReal_ne_top
    · refine ENNReal.ofReal_le_ofReal ?_
      have h1 : Real.exp (-m.ρ * t) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith [ht.1]
      have h2 := hC t ht
      rw [Real.norm_eq_abs] at h2
      have h3 : 0 ≤ Y m S x t.toNNReal ω := by unfold Y; positivity
      have := Real.exp_pos (-m.ρ * t)
      calc Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω ≤ 1 * Y m S x t.toNNReal ω := by gcongr
        _ ≤ C := by rw [one_mul]; exact le_trans (le_abs_self _) h2

lemma Ioc_meas (hS : IsSetting m P S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ) (T : ℝ) :
    Measurable fun ω => ∫⁻ t in Ioc (0 : ℝ) T,
      ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω) := by
  have hR := reg_of m P S hS
  set G : Ω × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (-m.ρ * p.2) * Y m S x p.2.toNNReal p.1)
  have hG : Measurable G := by
    have hY : Measurable fun p : Ω × ℝ => Y m S x p.2.toNNReal p.1 :=
      (Y_meas m hR x).comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
    exact ((Real.measurable_exp.comp (measurable_const.mul measurable_snd)).mul hY).ennreal_ofReal
  have hf : Measurable ((Prod.snd ⁻¹' Ioc (0 : ℝ) T).indicator G) :=
    hG.indicator (measurableSet_Ioc.preimage measurable_snd)
  have hc := circT_meas hI _ hf T
  convert hc using 1
  funext ω
  have e : (fun t => (Prod.snd ⁻¹' Ioc (0 : ℝ) T).indicator G (ω, t)) = (Ioc (0 : ℝ) T).indicator
      (fun t => ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω)) := by
    funext t; simp [Set.indicator, G]
  rw [e, setLIntegral_indicator measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Icc_self]

end FIN3
section FIN4

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma sum_conv (V : Ω → ℝ) (hV0 : ∀ ω, 0 ≤ V ω) (hVm : Measurable V) (g : ℕ → Ω → ℝ)
    (hg0 : ∀ k ω, 0 ≤ g k ω) (hgm : ∀ k, Measurable (g k))
    (hint : ∀ k, Integrable (fun ω => V ω * g k ω) P) (h : ℝ) (hh : 0 ≤ h) (N : ℕ) :
    ∑ k ∈ Finset.range N, h * ∫ ω, V ω * g k ω ∂P =
      (∫⁻ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
        ENNReal.ofReal h * ENNReal.ofReal (g k ω) ∂P).toReal := by
  have e1 : ∀ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N, ENNReal.ofReal h * ENNReal.ofReal (g k ω) =
      ∑ k ∈ Finset.range N, ENNReal.ofReal h * ENNReal.ofReal (V ω * g k ω) := by
    intro ω; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_mul (hV0 ω)]; ring
  simp_rw [e1]
  rw [lintegral_finsetSum (f := fun k ω => ENNReal.ofReal h * ENNReal.ofReal (V ω * g k ω))
    _ fun k _ => measurable_const.mul (hVm.mul (hgm k)).ennreal_ofReal, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hh, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun ω => mul_nonneg (hV0 ω) (hg0 k ω)) (hint k).aestronglyMeasurable]
  · intro k _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact ((lintegral_ofReal_ne_top_iff_integrable (hint k).aestronglyMeasurable
      (Eventually.of_forall fun ω => mul_nonneg (hV0 ω) (hg0 k ω))).2 (hint k))

lemma exp_grid_ev (a T ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Real.exp (a * (T / N)) ≤ 1 + ε := by
  have h1 : Tendsto (fun N : ℕ => Real.exp (a * (T / N))) atTop (𝓝 (Real.exp (a * 0))) := by
    refine (Real.continuous_exp.tendsto _).comp ?_
    exact (tendsto_const_div_atTop_nhds_zero_nat T).const_mul a
  rw [mul_zero, Real.exp_zero] at h1
  exact (h1.eventually (Iic_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)))

lemma tail_inner_meas (hR : Reg S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x T r : ℝ) :
    Measurable fun ω => ∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        (if r < X m S x I t.toNNReal ω then X m S x I t.toNNReal ω ^ 2 else 0)) := by
  have hXj := X_jmeas m hR hI x
  have hG : Measurable (fun p : ℝ × Ω => ENNReal.ofReal (Real.exp (-m.ρ * p.1) *
      (if r < X m S x I p.1.toNNReal p.2 then X m S x I p.1.toNNReal p.2 ^ 2 else 0))) := by
    refine ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul ?_).ennreal_ofReal
    exact Measurable.ite (measurableSet_lt measurable_const hXj) (hXj.pow_const 2) measurable_const
  exact hG.lintegral_prod_left'

lemma tail_lim (hS : IsSetting m P S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ) (i : Fin 2)
    (T : ℝ)
    (hfin : ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)) ∂P ≠ ⊤) :
    Tendsto (fun r : ℕ => ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        (if (r : ℝ) < X m S x I t.toNNReal ω then X m S x I t.toNNReal ω ^ 2 else 0))) ∂P)
      atTop (𝓝 0) := by
  have hR := reg_of m P S hS
  have hXj := X_jmeas m hR hI x
  have h1m : Measurable fun ω => ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) :=
    ((ind_meas hR i).mono (S.ℱ.le 0) le_rfl).ennreal_ofReal
  have h0 : (0 : ℝ≥0∞) = ∫⁻ ω, (0 : ℝ≥0∞) ∂P := by simp
  rw [h0]
  refine tendsto_lintegral_of_dominated_convergence (f := fun _ => 0)
    (F := fun (r : ℕ) ω => ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        (if (r : ℝ) < X m S x I t.toNNReal ω then X m S x I t.toNNReal ω ^ 2 else 0))))
    (fun ω => ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)))
    ?_ ?_ hfin ?_
  · intro r
    exact h1m.mul (tail_inner_meas m hR hI x T r)
  · intro r
    refine Eventually.of_forall fun ω => ?_
    refine mul_le_mul_of_nonneg_left (lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_) zero_le
    have := Real.exp_pos (-m.ρ * t)
    split_ifs
    · exact le_rfl
    · rw [mul_zero]; positivity
  · refine Eventually.of_forall fun ω => ?_
    obtain ⟨M, hM0, hM⟩ := X_bdd m hR hI x ω T
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ⌈M⌉₊] with r hr
    have hrM : M < (r : ℝ) := lt_of_le_of_lt (Nat.le_ceil M) (by exact_mod_cast hr)
    have : (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        (if (r : ℝ) < X m S x I t.toNNReal ω then X m S x I t.toNNReal ω ^ 2 else 0))) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ => 0) fun t ht => ?_]
      · simp
      · have := hM t (Ico_subset_Icc_self ht)
        have h2 : ¬ ((r : ℝ) < X m S x I t.toNNReal ω) := by
          push Not; exact le_trans (le_abs_self _) (this.trans hrM.le)
        simp [h2]
    rw [this, mul_zero]

end FIN4
section FIN5

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma ctrl_int (hS : IsSetting m P S) (hρ : 0 ≤ m.ρ) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I)
    (x : ℝ) (hx : 0 ≤ x) (i : Fin 2)
    (hX2 : ∀ s : ℝ≥0, Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      X m S x I s ω ^ 2) P) (s u : ℝ≥0) (hsu : s ≤ u) :
    Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (Real.exp (-m.ρ * (u : ℝ)) * Y m S x u ω * (Real.exp (I u ω) - Real.exp (I s ω)))) P ∧
    (∀ ω, 0 ≤ Real.exp (-m.ρ * (u : ℝ)) * Y m S x u ω * (Real.exp (I u ω) - Real.exp (I s ω))) ∧
    Measurable (fun ω => Real.exp (-m.ρ * (u : ℝ)) * Y m S x u ω *
      (Real.exp (I u ω) - Real.exp (I s ω))) := by
  have := hS.1
  have hR := reg_of m P S hS
  have hXm : ∀ t, Measurable (X m S x I t) := fun t =>
    (X_adapt m hS x I hI.1 t).mono (S.ℱ.le t) le_rfl
  have hIm : ∀ t, Measurable (I t) := fun t => (hI.1 t).mono (S.ℱ.le t) le_rfl
  have hYm : Measurable (Y m S x u) :=
    (Y_meas m hR x).comp (f := fun ω => (u, ω)) (measurable_const.prodMk measurable_id)
  have hmeas : Measurable (fun ω => Real.exp (-m.ρ * (u : ℝ)) * Y m S x u ω *
      (Real.exp (I u ω) - Real.exp (I s ω))) :=
    (measurable_const.mul hYm).mul ((hIm _).exp.sub (hIm _).exp)
  have hnn : ∀ ω, 0 ≤ Real.exp (-m.ρ * (u : ℝ)) * Y m S x u ω *
      (Real.exp (I u ω) - Real.exp (I s ω)) := fun ω => by
    have hY : 0 ≤ Y m S x u ω := by unfold Y; positivity
    have : Real.exp (I s ω) ≤ Real.exp (I u ω) := Real.exp_le_exp.2 (hI.2.2.1 ω hsu)
    have h2 : 0 ≤ Real.exp (I u ω) - Real.exp (I s ω) := by linarith
    positivity
  refine ⟨?_, hnn, hmeas⟩
  refine Integrable.mono' (int_X1 i _ (hXm u) (hX2 u) hR)
    (((ind_meas hR i).mono (S.ℱ.le 0) le_rfl).mul hmeas).aestronglyMeasurable ?_
  refine Eventually.of_forall fun ω => ?_
  have h0 := ind_nn (S := S) i ω
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (hnn ω))]
  refine mul_le_mul_of_nonneg_left ?_ h0
  have hY : 0 ≤ Y m S x u ω := by unfold Y; positivity
  have he1 : Real.exp (-m.ρ * (u : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [NNReal.coe_nonneg u]
  have hd : 0 ≤ Real.exp (I u ω) - Real.exp (I s ω) := by
    have : Real.exp (I s ω) ≤ Real.exp (I u ω) := Real.exp_le_exp.2 (hI.2.2.1 ω hsu)
    linarith
  have hs0 := Real.exp_pos (I s ω)
  rw [X_eq]
  calc Real.exp (-m.ρ * (u : ℝ)) * Y m S x u ω * (Real.exp (I u ω) - Real.exp (I s ω))
      ≤ 1 * Y m S x u ω * (Real.exp (I u ω) - Real.exp (I s ω)) := by gcongr
    _ ≤ Y m S x u ω * Real.exp (I u ω) := by nlinarith

end FIN5
section FIN6

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma ind_integrable [IsProbabilityMeasure P] (hR : Reg S) (i : Fin 2) (a : ℝ) :
    Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) * a) P := by
  refine Integrable.mono' (integrable_const |a|) ((((ind_meas hR i).mono (S.ℱ.le 0) le_rfl).mul
    measurable_const)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ind_nn i ω)]
  have := ind_le (S := S) i ω; have := abs_nonneg a; nlinarith

end FIN6
section FIN7

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma grid_coe (T : ℝ≥0) (N k : ℕ) : ((T * (k : ℝ≥0) / N : ℝ≥0) : ℝ) = (T : ℝ) * k / N := by
  push_cast; ring

lemma grid_nn (T : ℝ≥0) (N k : ℕ) : (T * (k : ℝ≥0) / N : ℝ≥0) = ((T : ℝ) * k / N).toNNReal := by
  rw [← grid_coe, Real.toNNReal_coe]

lemma sum_fin (V : Ω → ℝ) (hV0 : ∀ ω, 0 ≤ V ω) (hVm : Measurable V) (g : ℕ → Ω → ℝ)
    (hg0 : ∀ k ω, 0 ≤ g k ω) (hgm : ∀ k, Measurable (g k))
    (hint : ∀ k, Integrable (fun ω => V ω * g k ω) P) (h : ℝ) (N : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
        ENNReal.ofReal h * ENNReal.ofReal (g k ω) ∂P) ≠ ⊤ := by
  have e1 : ∀ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N, ENNReal.ofReal h * ENNReal.ofReal (g k ω) =
      ∑ k ∈ Finset.range N, ENNReal.ofReal h * ENNReal.ofReal (V ω * g k ω) := by
    intro ω; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_mul (hV0 ω)]; ring
  simp_rw [e1]
  rw [lintegral_finsetSum (f := fun k ω => ENNReal.ofReal h * ENNReal.ofReal (V ω * g k ω))
    _ fun k _ => measurable_const.mul (hVm.mul (hgm k)).ennreal_ofReal]
  refine ENNReal.sum_ne_top.2 fun k _ => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  exact ((lintegral_ofReal_ne_top_iff_integrable (hint k).aestronglyMeasurable
    (Eventually.of_forall fun ω => mul_nonneg (hV0 ω) (hg0 k ω))).2 (hint k))

end FIN7
section FO

variable (m : Params) {S : Setting Ω}

noncomputable def gB (S : Setting Ω) (a : Fin 2 → ℝ) (x : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  Real.log (a (S.ε s ω) / x) + (m.δ * (s : ℝ) + sigSqInt m S s ω / 2) - S.M s ω

lemma barrier_eq (a : Fin 2 → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    barrier m S a x t ω = max 0 (⨆ s : Icc (0 : ℝ≥0) t, gB m S a x s ω) := rfl

lemma gB_cont_part (hR : Reg S) (ω : Ω) :
    Continuous fun s : ℝ≥0 => m.δ * (s : ℝ) + sigSqInt m S s ω / 2 - S.M s ω := by
  have := sigSqInt_cont m hR ω
  have := hR.Mcont ω
  fun_prop

lemma gB_le (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω) (t : ℝ≥0) :
    ∃ C, ∀ s : ℝ≥0, s ≤ t → gB m S a x s ω ≤ C := by
  obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).bddAbove_image
    (gB_cont_part m hR ω).continuousOn
  refine ⟨max (Real.log (a 0 / x)) (Real.log (a 1 / x)) + C1, fun s hs => ?_⟩
  have h1 : Real.log (a (S.ε s ω) / x) ≤ max (Real.log (a 0 / x)) (Real.log (a 1 / x)) := by
    rcases Fin.exists_fin_two.mp ⟨S.ε s ω, rfl⟩ with h | h <;> rw [h]
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h2 := hC1 ⟨s, ⟨zero_le, hs⟩, rfl⟩
  unfold gB
  linarith

lemma gB_bdd (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω) (t : ℝ≥0) :
    BddAbove (Set.range fun s : Icc (0 : ℝ≥0) t => gB m S a x s ω) := by
  obtain ⟨C, hC⟩ := gB_le m hR a x ω t
  exact ⟨C, by rintro _ ⟨s, rfl⟩; exact hC s s.2.2⟩

lemma Y_exp_gB {a : Fin 2 → ℝ} (ha : ∀ j, 0 < a j) {x : ℝ} (hx : 0 < x) (s : ℝ≥0) (ω : Ω) :
    Y m S x s ω * Real.exp (gB m S a x s ω) = a (S.ε s ω) := by
  unfold Y gB
  rw [mul_assoc, ← Real.exp_add]
  have e : -(m.δ * (s : ℝ) + sigSqInt m S s ω / 2) + S.M s ω +
      (Real.log (a (S.ε s ω) / x) + (m.δ * (s : ℝ) + sigSqInt m S s ω / 2) - S.M s ω) =
      Real.log (a (S.ε s ω) / x) := by ring
  rw [e, Real.exp_log (div_pos (ha _) hx)]
  field_simp

lemma gB_le_barrier (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    gB m S a x t ω ≤ barrier m S a x t ω := by
  rw [barrier_eq]
  exact le_max_of_le_right (le_ciSup (gB_bdd m hR a x ω t) ⟨t, ⟨zero_le, le_rfl⟩⟩)

lemma barrier_nonneg' (a : Fin 2 → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ barrier m S a x t ω := by rw [barrier_eq]; exact le_max_left _ _

lemma Xb_ge (hR : Reg S) {a : Fin 2 → ℝ} (ha : ∀ j, 0 < a j) {x : ℝ} (hx : 0 < x)
    (t : ℝ≥0) (ω : Ω) : a (S.ε t ω) ≤ X m S x (barrier m S a x) t ω := by
  rw [X_eq, ← Y_exp_gB m ha hx t ω]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (gB_le_barrier m hR a x t ω))
    (Y_pos (S := S) m x hx t ω).le

lemma barrier_le_of (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (s : ℝ≥0) (ω : Ω) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ u : ℝ≥0, u ≤ s → gB m S a x u ω ≤ c) : barrier m S a x s ω ≤ c := by
  have : Nonempty (Icc (0 : ℝ≥0) s) := ⟨⟨0, le_rfl, zero_le⟩⟩
  rw [barrier_eq]
  exact max_le hc (ciSup_le fun u => h u u.2.2)

lemma barrier_zero_eq (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω) :
    barrier m S a x 0 ω = max 0 (gB m S a x 0 ω) := by
  have : Nonempty (Icc (0 : ℝ≥0) 0) := ⟨⟨0, le_rfl, le_rfl⟩⟩
  rw [barrier_eq]; congr 1
  refine le_antisymm (ciSup_le fun u => ?_)
    (le_ciSup_of_le (gB_bdd m hR a x ω 0) ⟨0, ⟨le_rfl, le_rfl⟩⟩ le_rfl)
  have : (u : ℝ≥0) = 0 := le_antisymm u.2.2 zero_le
  rw [this]

end FO

section ERR1
lemma cell_card (T : ℝ) (hT : 0 ≤ T) (N : ℕ) (t : ℝ) :
    ((Finset.range N).filter (fun k : ℕ => t ∈ Ioc (T * k / N) (T * (k + 1) / N))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro j hj k hk
  simp only [Finset.mem_filter, mem_Ioc] at hj hk
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : T * ((j : ℝ) + 1) / N ≤ T * k / N := by
      gcongr; exact_mod_cast h
    linarith [hj.2.2, hk.2.1]
  · have : T * ((k : ℝ) + 1) / N ≤ T * j / N := by
      gcongr; exact_mod_cast h
    linarith [hj.2.1, hk.2.2]

end ERR1
section ERR2
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

noncomputable def tauW (u u' : ℝ≥0) (j k : ℕ) : ℝ≥0 := u + ((k : ℝ≥0) / 2 ^ j) * (u' - u)

lemma tauW_le {u u' : ℝ≥0} (hu : u ≤ u') {j k : ℕ} (hk : k ≤ 2 ^ j) : tauW u u' j k ≤ u' := by
  unfold tauW
  have h1 : (k : ℝ≥0) / 2 ^ j ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hk
  calc u + (k : ℝ≥0) / 2 ^ j * (u' - u) ≤ u + 1 * (u' - u) := by gcongr
    _ = u' := by rw [one_mul, add_tsub_cancel_of_le hu]

lemma tauW_approx {u u' : ℝ≥0} (hu : u ≤ u') {s : ℝ≥0} (hs : s ∈ Icc u u') :
    ∃ k : ℕ → ℕ, (∀ j, k j ≤ 2 ^ j) ∧ Tendsto (fun j => tauW u u' j (k j)) atTop (𝓝 s) := by
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = (u' : ℝ) - u := ⟨_, rfl⟩
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = (s : ℝ) - u := ⟨_, rfl⟩
  have hd : 0 ≤ d := by rw [hd_def]; exact sub_nonneg.2 (by exact_mod_cast hu)
  have he0 : 0 ≤ e := by rw [he_def]; exact sub_nonneg.2 (by exact_mod_cast hs.1)
  have hed : e ≤ d := by
    rw [he_def, hd_def]; have : (s:ℝ) ≤ u' := by exact_mod_cast hs.2
    linarith
  have hnn : ∀ j : ℕ, 0 ≤ (2:ℝ) ^ j * e / d := fun j =>
    div_nonneg (mul_nonneg (by positivity) he0) hd
  refine ⟨fun j => ⌊(2:ℝ) ^ j * e / d⌋₊, fun j => ?_, ?_⟩
  · apply Nat.floor_le_of_le
    rcases hd.eq_or_lt with h | h
    · rw [← h, div_zero]; positivity
    · rw [mul_div_assoc]; push_cast
      calc (2:ℝ) ^ j * (e / d) ≤ 2 ^ j * 1 := by gcongr; exact (div_le_one h).2 hed
        _ = 2 ^ j := mul_one _
  · rw [← NNReal.tendsto_coe]
    have hcoe : ∀ j : ℕ, ((tauW u u' j ⌊(2:ℝ) ^ j * e / d⌋₊ : ℝ≥0) : ℝ) =
        u + (⌊(2:ℝ) ^ j * e / d⌋₊ : ℝ) / 2 ^ j * d := by
      intro j; rw [hd_def]; simp [tauW, NNReal.coe_sub hu]
    simp_rw [hcoe]
    have hsu : (s : ℝ) = u + e := by rw [he_def]; ring
    have hb : ∀ j : ℕ, |(u : ℝ) + (⌊(2:ℝ) ^ j * e / d⌋₊ : ℝ) / 2 ^ j * d - s| ≤ d / 2 ^ j := by
      intro j
      have h2j : (0:ℝ) < 2 ^ j := by positivity
      rcases hd.eq_or_lt with h | h
      · have he : e = 0 := le_antisymm (h ▸ hed) he0
        rw [hsu, he, ← h]; simp
      · obtain ⟨f, hf⟩ : ∃ f : ℝ, f = (⌊(2:ℝ) ^ j * e / d⌋₊ : ℝ) := ⟨_, rfl⟩
        rw [← hf]
        have h1 : f ≤ 2 ^ j * e / d := hf ▸ Nat.floor_le (hnn j)
        have h2 : 2 ^ j * e / d < f + 1 := hf ▸ Nat.lt_floor_add_one _
        rw [le_div_iff₀ h] at h1
        rw [div_lt_iff₀ h] at h2
        have k1 : f / 2 ^ j * d ≤ e := by
          rw [div_mul_eq_mul_div, div_le_iff₀ h2j]; linarith
        have k2 : e < f / 2 ^ j * d + d / 2 ^ j := by
          rw [div_mul_eq_mul_div, ← add_div, lt_div_iff₀ h2j]; linarith
        rw [hsu, abs_le]
        constructor <;> linarith [div_nonneg hd h2j.le]
    have hlim : Tendsto (fun j : ℕ => d / 2 ^ j) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul d
      rw [mul_zero] at this
      refine this.congr fun j => ?_
      rw [div_pow, one_pow, mul_one_div]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun j => norm_nonneg _) (fun j => by rw [Real.norm_eq_abs]; exact hb j) hlim

lemma supE_meas (hR : Reg S) (c : ℝ) (T : ℝ≥0) :
    Measurable (fun ω => ⨆ s : Icc (0 : ℝ≥0) T, ENNReal.ofReal (Real.exp (c * S.M s ω))) := by
  have hfm : ∀ s : ℝ≥0, Measurable fun ω => ENNReal.ofReal (Real.exp (c * S.M s ω)) :=
    fun s => ((hR.Mmeas s).const_mul c).exp.ennreal_ofReal
  have heq : (fun ω => ⨆ s : Icc (0 : ℝ≥0) T, ENNReal.ofReal (Real.exp (c * S.M s ω))) =
      fun ω => ⨆ j : ℕ, ⨆ k : Fin (2 ^ j + 1),
        ENNReal.ofReal (Real.exp (c * S.M (tauW 0 T j k) ω)) := by
    funext ω
    refine le_antisymm (iSup_le fun ⟨s, hs⟩ => ?_) (iSup_le fun j => iSup_le fun k => ?_)
    · obtain ⟨k, hk, hlim⟩ := tauW_approx (zero_le (a := T)) hs
      have hcont : Continuous fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (c * S.M t ω)) :=
        ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (hR.Mcont ω)))
      refine le_of_tendsto' ((hcont.tendsto s).comp hlim) fun j => ?_
      exact le_iSup_of_le j (le_iSup_of_le (⟨k j, Nat.lt_succ_of_le (hk j)⟩ : Fin (2 ^ j + 1)) le_rfl)
    · exact le_iSup_of_le (⟨tauW 0 T j k, zero_le (a := _),
        tauW_le (zero_le (a := T)) (Nat.lt_succ_iff.1 k.2)⟩ : Icc (0 : ℝ≥0) T) le_rfl
  rw [heq]
  exact Measurable.iSup fun j => Measurable.iSup fun k => hfm _

lemma M_extr (hR : Reg S) (T : ℝ≥0) (ω : Ω) :
    ∃ s1 ∈ Icc (0 : ℝ≥0) T, ∃ s2 ∈ Icc (0 : ℝ≥0) T,
      ∀ s ∈ Icc (0 : ℝ≥0) T, S.M s2 ω ≤ S.M s ω ∧ S.M s ω ≤ S.M s1 ω := by
  obtain ⟨s1, hs1, h1⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le (a := T)))
    (hR.Mcont ω).continuousOn
  obtain ⟨s2, hs2, h2⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le (a := T)))
    (hR.Mcont ω).continuousOn
  exact ⟨s1, hs1, s2, hs2, fun s hs => ⟨h2 hs, h1 hs⟩⟩

lemma Y_le_expM (hR : Reg S) (hδ : 0 ≤ m.δ) {x : ℝ} (hx : 0 < x) (t : ℝ≥0) (ω : Ω) :
    Y m S x t ω ≤ x * Real.exp (S.M t ω) := by
  unfold Y
  have h0 := (sig_incr m hR ω (zero_le (a := t))).1
  have hz : sigSqInt m S 0 ω = 0 := by simp [sigSqInt]
  rw [hz, sub_zero] at h0
  have : 0 ≤ m.δ * (t : ℝ) := mul_nonneg hδ t.2
  gcongr
  linarith

lemma a_le_max (a : Fin 2 → ℝ) (j : Fin 2) : a j ≤ max (a 0) (a 1) := by
  fin_cases j <;> simp

lemma barrier_exp_le (hR : Reg S) (hδ : 0 ≤ m.δ) {a : Fin 2 → ℝ} (ha : ∀ j, 0 < a j)
    {x : ℝ} (hx : 0 < x) (T : ℝ≥0) (ω : Ω) (s2 : ℝ≥0)
    (hs2 : ∀ s ∈ Icc (0 : ℝ≥0) T, S.M s2 ω ≤ S.M s ω) :
    Real.exp (barrier m S a x T ω) ≤ 1 + Real.exp (Real.log (max (a 0) (a 1) / x) + m.δ * T
      + smax m * T / 2) * Real.exp (- S.M s2 ω) := by
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = Real.log (max (a 0) (a 1) / x) + m.δ * T + smax m * T / 2 :=
    ⟨_, rfl⟩
  rw [← hC0]
  have hb : barrier m S a x T ω ≤ max 0 (C0 - S.M s2 ω) := by
    refine barrier_le_of m hR a x T ω _ (le_max_left _ _) (fun u hu => ?_)
    refine le_trans ?_ (le_max_right _ _)
    unfold gB
    have h1 : Real.log (a (S.ε u ω) / x) ≤ Real.log (max (a 0) (a 1) / x) :=
      Real.log_le_log (div_pos (ha _) hx) (div_le_div_of_nonneg_right (a_le_max a _) hx.le)
    have h2 : sigSqInt m S u ω ≤ smax m * T := (sigSqInt_le m hR u ω).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (smax_nonneg m))
    have h3 : m.δ * (u : ℝ) ≤ m.δ * T := mul_le_mul_of_nonneg_left (by exact_mod_cast hu) hδ
    have h4 := hs2 u ⟨zero_le (a := u), hu⟩
    rw [hC0]; linarith
  calc Real.exp (barrier m S a x T ω) ≤ Real.exp (max 0 (C0 - S.M s2 ω)) := Real.exp_le_exp.2 hb
    _ ≤ 1 + Real.exp C0 * Real.exp (- S.M s2 ω) := by
        rw [← Real.exp_add]
        rcases le_total 0 (C0 - S.M s2 ω) with h | h
        · rw [max_eq_right h, show C0 + -S.M s2 ω = C0 - S.M s2 ω by ring]; linarith
        · rw [max_eq_left h, Real.exp_zero]; linarith [Real.exp_pos (C0 + -S.M s2 ω)]

end ERR2

section FIN8

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma grid_h (T : ℝ≥0) (N : ℕ) : ((T / N : ℝ≥0) : ℝ) = (T : ℝ) / N := by push_cast; ring

lemma int_a [IsProbabilityMeasure P] (hS : IsSetting m P S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I)
    (x : ℝ) (hx : 0 ≤ x) (i : Fin 2) (Q : Fin 2 → ℝ) (hη : ∀ j, 0 ≤ eta m Q j)
    (hX2 : ∀ s : ℝ≥0, Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      X m S x I s ω ^ 2) P) (s : ℝ≥0) (r : ℝ) :
    Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (Real.exp (-m.ρ * r) * eta m Q (S.ε s ω) * X m S x I s ω)) P ∧
    Measurable (fun ω => Real.exp (-m.ρ * r) * eta m Q (S.ε s ω) * X m S x I s ω) ∧
    ∀ ω, 0 ≤ Real.exp (-m.ρ * r) * eta m Q (S.ε s ω) * X m S x I s ω := by
  have hR := reg_of m P S hS
  have hXm : Measurable (X m S x I s) := (X_adapt m hS x I hI.1 s).mono (S.ℱ.le s) le_rfl
  have hεm : Measurable (S.ε s) := (hR.adapt s).mono (S.ℱ.le s) le_rfl
  have h1m : Measurable fun ω => if S.ε 0 ω = i then (1 : ℝ) else 0 :=
    (ind_meas hR i).mono (S.ℱ.le 0) le_rfl
  have hηm : Measurable fun ω => eta m Q (S.ε s ω) := (Measurable.of_discrete (f := eta m Q)).comp hεm
  have hX0 : ∀ ω, 0 ≤ X m S x I s ω := fun ω => by unfold X; positivity
  have hmeas : Measurable (fun ω => Real.exp (-m.ρ * r) * eta m Q (S.ε s ω) * X m S x I s ω) :=
    (measurable_const.mul hηm).mul hXm
  have hnn : ∀ ω, 0 ≤ Real.exp (-m.ρ * r) * eta m Q (S.ε s ω) * X m S x I s ω := fun ω => by
    have := hη (S.ε s ω); have := hX0 ω; positivity
  refine ⟨?_, hmeas, hnn⟩
  set E := |eta m Q 0| + |eta m Q 1|
  refine Integrable.mono' ((int_X1 i _ hXm (hX2 s) hR).const_mul (Real.exp (-m.ρ * r) * E))
    (h1m.mul hmeas).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have h0 := ind_nn (S := S) i ω
  have hb := epsG_bdd (eta m Q) (S.ε s ω)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (hnn ω))]
  have := hX0 ω
  have := Real.exp_pos (-m.ρ * r)
  calc (if S.ε 0 ω = i then (1 : ℝ) else 0) * (Real.exp (-m.ρ * r) * eta m Q (S.ε s ω) * X m S x I s ω)
      = Real.exp (-m.ρ * r) * eta m Q (S.ε s ω) * ((if S.ε 0 ω = i then (1 : ℝ) else 0) * X m S x I s ω) := by ring
    _ ≤ Real.exp (-m.ρ * r) * E * ((if S.ε 0 ω = i then (1 : ℝ) else 0) * X m S x I s ω) := by
        gcongr; exact le_trans (le_abs_self _) hb

lemma int_b [IsProbabilityMeasure P] (hS : IsSetting m P S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I)
    (x : ℝ) (i : Fin 2)
    (hX2 : ∀ s : ℝ≥0, Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      X m S x I s ω ^ 2) P) (s : ℝ≥0) (r : ℝ) :
    Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (Real.exp (-m.ρ * r) * X m S x I s ω ^ 2)) P ∧
    Measurable (fun ω => Real.exp (-m.ρ * r) * X m S x I s ω ^ 2) ∧
    ∀ ω, 0 ≤ Real.exp (-m.ρ * r) * X m S x I s ω ^ 2 := by
  have hXm : Measurable (X m S x I s) := (X_adapt m hS x I hI.1 s).mono (S.ℱ.le s) le_rfl
  refine ⟨((hX2 s).const_mul (Real.exp (-m.ρ * r))).congr (Eventually.of_forall fun ω => by
    simp only; ring), measurable_const.mul (hXm.pow_const 2), fun ω => by positivity⟩

lemma int_t [IsProbabilityMeasure P] (hS : IsSetting m P S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I)
    (x : ℝ) (i : Fin 2)
    (hX2 : ∀ s : ℝ≥0, Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      X m S x I s ω ^ 2) P) (n : ℝ) (s : ℝ≥0) (r : ℝ) :
    Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (Real.exp (-m.ρ * r) * (if n < X m S x I s ω then X m S x I s ω ^ 2 else 0))) P ∧
    Measurable (fun ω => Real.exp (-m.ρ * r) * (if n < X m S x I s ω then X m S x I s ω ^ 2 else 0)) ∧
    ∀ ω, 0 ≤ Real.exp (-m.ρ * r) * (if n < X m S x I s ω then X m S x I s ω ^ 2 else 0) := by
  have hR := reg_of m P S hS
  have hXm : Measurable (X m S x I s) := (X_adapt m hS x I hI.1 s).mono (S.ℱ.le s) le_rfl
  have h1m : Measurable fun ω => if S.ε 0 ω = i then (1 : ℝ) else 0 :=
    (ind_meas hR i).mono (S.ℱ.le 0) le_rfl
  have hmeas : Measurable (fun ω => Real.exp (-m.ρ * r) *
      (if n < X m S x I s ω then X m S x I s ω ^ 2 else 0)) :=
    measurable_const.mul (Measurable.ite (measurableSet_lt measurable_const hXm) (hXm.pow_const 2)
      measurable_const)
  have hnn : ∀ ω, 0 ≤ Real.exp (-m.ρ * r) * (if n < X m S x I s ω then X m S x I s ω ^ 2 else 0) :=
    fun ω => by split_ifs <;> positivity
  refine ⟨?_, hmeas, hnn⟩
  refine Integrable.mono' (int_b m hS hI x i hX2 s r).1 (h1m.mul hmeas).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  have h0 := ind_nn (S := S) i ω
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (hnn ω))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) h0
  split_ifs <;> nlinarith [sq_nonneg (X m S x I s ω)]

end FIN8

section CV1

lemma cellk_spec (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : t ∈ Ioc 0 T) :
    ⌈N * t / T⌉₊ - 1 < N ∧
      t ∈ Ioc (T * ((⌈N * t / T⌉₊ - 1 : ℕ) : ℝ) / N) (T * (((⌈N * t / T⌉₊ - 1 : ℕ) : ℝ) + 1) / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hq0 : 0 < N * t / T := by have := ht.1; positivity
  have hc1 : 1 ≤ ⌈N * t / T⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hq0).ne'
  have hcN : ⌈N * t / T⌉₊ ≤ N := by
    rw [Nat.ceil_le, div_le_iff₀ hT]; nlinarith [ht.2]
  have hcast : (((⌈N * t / T⌉₊ - 1 : ℕ) : ℝ) + 1) = (⌈N * t / T⌉₊ : ℝ) := by
    rw [Nat.cast_sub hc1]; push_cast; ring
  refine ⟨by omega, ?_, ?_⟩
  · rw [div_lt_iff₀ hNr]
    have h1 := Nat.ceil_lt_add_one hq0.le
    rw [← hcast] at h1
    have h2 : ((⌈N * t / T⌉₊ - 1 : ℕ) : ℝ) < N * t / T := by linarith
    rw [lt_div_iff₀ hT] at h2; linarith
  · rw [hcast, le_div_iff₀ hNr]
    have h1 := Nat.le_ceil (N * t / T)
    rw [div_le_iff₀ hT] at h1; linarith

lemma riemann_right_conv (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] (G : ℝ → ℝ)
    (hG0 : ∀ t, 0 ≤ G t) (T : ℝ) (hT : 0 < T) (Gb : ℝ) (hGb : ∀ t ∈ Ioc 0 T, G t ≤ Gb)
    (hrc : ∀ t ∈ Ioc 0 T, ContinuousWithinAt G (Ici t) t) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      ENNReal.ofReal (G (T * (k + 1) / N)) * μ (Ioc (T * k / N) (T * (k + 1) / N))) atTop
      (𝓝 (∫⁻ t in Ioc 0 T, ENNReal.ofReal (G t) ∂μ)) := by
  set F : ℕ → ℝ → ℝ≥0∞ := fun N t => ∑ k ∈ Finset.range N,
    (Ioc (T * k / N) (T * (k + 1) / N)).indicator (fun _ => ENNReal.ofReal (G (T * (k + 1) / N))) t
    with hF
  have hFm : ∀ N, Measurable (F N) := fun N =>
    Finset.measurable_sum _ fun k _ => (measurable_const.indicator measurableSet_Ioc)
  have hint : ∀ N, ∫⁻ t, F N t ∂μ = ∑ k ∈ Finset.range N,
      ENNReal.ofReal (G (T * (k + 1) / N)) * μ (Ioc (T * k / N) (T * (k + 1) / N)) := by
    intro N
    rw [hF, lintegral_finset_sum _ (fun k _ => measurable_const.indicator measurableSet_Ioc)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lintegral_indicator_const measurableSet_Ioc]
  simp_rw [← hint]
  have hsupp : ∀ N t, t ∉ Ioc 0 T → F N t = 0 := by
    intro N t ht
    rw [hF]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    refine indicator_of_notMem (fun htk => ht ⟨?_, ?_⟩) _
    · have : 0 ≤ T * k / N := by positivity
      exact lt_of_le_of_lt this htk.1
    · refine htk.2.trans ?_
      have hpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      rw [div_le_iff₀ hpos]
      have : ((k : ℝ) + 1) ≤ N := by exact_mod_cast hk
      nlinarith
  -- value on Ioc 0 T
  have hval : ∀ N, 0 < N → ∀ t ∈ Ioc 0 T, F N t =
      ENNReal.ofReal (G (T * (((⌈N * t / T⌉₊ - 1 : ℕ) : ℝ) + 1) / N)) := by
    intro N hN t ht
    obtain ⟨hkN, hkt⟩ := cellk_spec T hT N hN t ht
    rw [hF]; dsimp only
    rw [Finset.sum_eq_single (⌈N * t / T⌉₊ - 1)]
    · rw [indicator_of_mem hkt]
    · intro j hj hne
      refine indicator_of_notMem (fun hjt => hne ?_) _
      have hc := cell_card T hT.le N t
      rw [Finset.card_le_one] at hc
      exact hc j (Finset.mem_filter.2 ⟨hj, hjt⟩) _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hkN, hkt⟩)
    · intro h; exact absurd (Finset.mem_range.2 hkN) h
  set bnd : ℝ → ℝ≥0∞ := (Ioc 0 T).indicator (fun _ => ENNReal.ofReal Gb) with hbnd
  have hle_bnd : ∀ N t, F N t ≤ bnd t := by
    intro N t
    by_cases ht : t ∈ Ioc 0 T
    · rw [hbnd, indicator_of_mem ht]
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · subst h0; simp [hF]
      · rw [hval N hpos t ht]
        obtain ⟨hkN, hkt⟩ := cellk_spec T hT N hpos t ht
        refine ENNReal.ofReal_le_ofReal (hGb _ ⟨lt_of_lt_of_le ht.1 hkt.2, ?_⟩)
        have hNr : (0:ℝ) < N := by exact_mod_cast hpos
        rw [div_le_iff₀ hNr]
        have : (((⌈N * t / T⌉₊ - 1 : ℕ) : ℝ) + 1) ≤ N := by exact_mod_cast hkN
        nlinarith
    · rw [hsupp N t ht]; exact bot_le
  have hfin : ∫⁻ t, bnd t ∂μ ≠ ⊤ := by
    rw [hbnd, lintegral_indicator_const measurableSet_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  have hlim : ∀ t, Tendsto (fun N => F N t) atTop
      (𝓝 ((Ioc 0 T).indicator (fun t => ENNReal.ofReal (G t)) t)) := by
    intro t
    by_cases ht : t ∈ Ioc 0 T
    · rw [indicator_of_mem ht]
      have hr : Tendsto (fun N : ℕ => T * (((⌈N * t / T⌉₊ - 1 : ℕ) : ℝ) + 1) / N) atTop (𝓝[≥] t) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have hlo : ∀ N : ℕ, 0 < N → t ≤ T * (((⌈N * t / T⌉₊ - 1 : ℕ) : ℝ) + 1) / N :=
            fun N hN => (cellk_spec T hT N hN t ht).2.2
          have hup : ∀ N : ℕ, 0 < N → T * (((⌈N * t / T⌉₊ - 1 : ℕ) : ℝ) + 1) / N ≤ t + T / N := by
            intro N hN
            have h := (cellk_spec T hT N hN t ht).2.1
            have e : T * (((⌈N * t / T⌉₊ - 1 : ℕ) : ℝ) + 1) / N =
                T * ((⌈N * t / T⌉₊ - 1 : ℕ) : ℝ) / N + T / N := by ring
            rw [e]; linarith
          have h1 : Tendsto (fun N : ℕ => t + T / N) atTop (𝓝 t) := by
            simpa using (tendsto_const_nhds (x := t)).add (tendsto_const_div_atTop_nhds_zero_nat T)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
          · filter_upwards [eventually_gt_atTop 0] with N hN using hlo N hN
          · filter_upwards [eventually_gt_atTop 0] with N hN using hup N hN
        · filter_upwards [eventually_gt_atTop 0] with N hN
          exact (cellk_spec T hT N hN t ht).2.2
      have := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hrc t ht).tendsto.comp hr))
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      exact (hval N hN t ht).symm
    · rw [indicator_of_notMem ht]
      have : (fun N => F N t) = fun _ => 0 := funext fun N => hsupp N t ht
      rw [this]; exact tendsto_const_nhds
  have hdct := tendsto_lintegral_of_dominated_convergence bnd hFm
    (fun N => ae_of_all _ (hle_bnd N)) hfin (ae_of_all _ hlim)
  rwa [lintegral_indicator measurableSet_Ioc] at hdct

lemma riemann_left_conv (T : ℝ) (hT : 0 < T) (f : ℝ → ℝ≥0∞) (Cb : ℝ≥0∞) (hCb : Cb ≠ ⊤)
    (hfb : ∀ t ∈ Ico 0 T, f t ≤ Cb)
    (hf : ∀ᵐ t ∂(volume.restrict (Ico 0 T)), ContinuousWithinAt f (Iic t) t) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ENNReal.ofReal (T / N) * f (T * k / N)) atTop
      (𝓝 (∫⁻ t in Ico 0 T, f t)) := by
  have hsupp : ∀ N t, t ∉ Ico 0 T → stepf T f N t = 0 := by
    intro N t ht
    unfold stepf
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    refine indicator_of_notMem (fun htk => ht ⟨?_, ?_⟩) _
    · have : 0 ≤ T * k / N := by positivity
      exact this.trans htk.1
    · refine htk.2.trans_le ?_
      have hpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      rw [div_le_iff₀ hpos]
      have : ((k : ℝ) + 1) ≤ N := by exact_mod_cast hk
      nlinarith
  set bnd : ℝ → ℝ≥0∞ := (Ico 0 T).indicator (fun _ => Cb) with hbnd
  have hle : ∀ N t, stepf T f N t ≤ bnd t := by
    intro N t
    by_cases ht : t ∈ Ico 0 T
    · rw [hbnd, indicator_of_mem ht]
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · subst h0; simp [stepf]
      · rw [stepf_eq T hT f N hpos t ht]
        refine hfb _ ⟨by positivity, ?_⟩
        have hNr : (0:ℝ) < N := by exact_mod_cast hpos
        have hk := (floor_cell T hT N hpos t ht.1 ⌊t * N / T⌋₊).2 rfl
        exact lt_of_le_of_lt hk.1 ht.2
    · rw [hsupp N t ht]; exact bot_le
  have hfin : ∫⁻ t, bnd t ≠ ⊤ := by
    rw [hbnd, lintegral_indicator_const measurableSet_Ico, Real.volume_Ico]
    exact ENNReal.mul_ne_top hCb ENNReal.ofReal_ne_top
  have hlim : ∀ᵐ t, Tendsto (fun N => stepf T f N t) atTop
      (𝓝 ((Ico 0 T).indicator f t)) := by
    have h2 := (ae_restrict_iff' measurableSet_Ico).1 hf
    filter_upwards [h2] with t ht
    by_cases htm : t ∈ Ico 0 T
    · rw [indicator_of_mem htm]; exact stepf_tendsto T hT f t htm (ht htm)
    · rw [indicator_of_notMem htm]
      have : (fun N => stepf T f N t) = fun _ => 0 := funext fun N => hsupp N t htm
      rw [this]; exact tendsto_const_nhds
  have hdct := tendsto_lintegral_of_dominated_convergence bnd (fun N => stepf_meas T f N)
    (fun N => ae_of_all _ (hle N)) hfin hlim
  rw [lintegral_indicator measurableSet_Ico] at hdct
  refine hdct.congr fun N => ?_
  exact stepf_lintegral T hT.le f N

end CV1

section CV2
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma sq_dom_alg (x M1 M2 C0 : ℝ) :
    (x * Real.exp M1 * (1 + Real.exp C0 * Real.exp (-M2))) ^ 2 ≤
      2 * x ^ 2 * Real.exp (2 * M1) + x ^ 2 * Real.exp (2 * C0) *
        (Real.exp (4 * M1) + Real.exp (-4 * M2)) := by
  have e1 : (x * Real.exp M1) ^ 2 = x ^ 2 * Real.exp (2 * M1) := by
    rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  have e2 : Real.exp (2 * C0) = Real.exp C0 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have e3 : Real.exp (4 * M1) = Real.exp (2 * M1) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e4 : Real.exp (-4 * M2) = Real.exp (-M2) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_pow, e1, e2, e3, e4]
  have hp1 := Real.exp_pos (2 * M1)
  have hp2 := Real.exp_pos (-M2)
  have hp3 := Real.exp_pos C0
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have k1 : (1 + Real.exp C0 * Real.exp (-M2)) ^ 2 ≤ 2 + 2 * (Real.exp C0 * Real.exp (-M2)) ^ 2 := by
    nlinarith [sq_nonneg (1 - Real.exp C0 * Real.exp (-M2))]
  have k2 : 2 * Real.exp (2 * M1) * Real.exp (-M2) ^ 2 ≤
      Real.exp (2 * M1) ^ 2 + Real.exp (-M2) ^ 4 := by
    nlinarith [sq_nonneg (Real.exp (2 * M1) - Real.exp (-M2) ^ 2)]
  have k3 := mul_le_mul_of_nonneg_left k1 (mul_nonneg hx2 hp1.le)
  have k4 := mul_le_mul_of_nonneg_left k2 (mul_nonneg hx2 (pow_nonneg hp3.le 2))
  nlinarith [k3, k4]

/-- the measurable dominating function `D(ω)` -/
noncomputable def Dsq (S : Setting Ω) (a : Fin 2 → ℝ) (x : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * x ^ 2) * (⨆ s : Icc (0 : ℝ≥0) T, ENNReal.ofReal (Real.exp (2 * S.M s ω))) +
  ENNReal.ofReal (x ^ 2 * Real.exp (2 * (Real.log (max (a 0) (a 1) / x) + m.δ * T + smax m * T / 2))) *
    ((⨆ s : Icc (0 : ℝ≥0) T, ENNReal.ofReal (Real.exp (4 * S.M s ω))) +
     (⨆ s : Icc (0 : ℝ≥0) T, ENNReal.ofReal (Real.exp (-4 * S.M s ω))))

lemma Dsq_meas (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (T : ℝ≥0) : Measurable (Dsq m S a x T) := by
  unfold Dsq
  exact ((supE_meas hR 2 T).const_mul _).add
    (((supE_meas hR 4 T).add (supE_meas hR (-4) T)).const_mul _)

lemma Dsq_fin (hS : IsSetting m P S) (a : Fin 2 → ℝ) (x : ℝ) (T : ℝ≥0) :
    ∫⁻ ω, Dsq m S a x T ω ∂P ≠ ⊤ := by
  have hR := reg_of m P S hS
  have hSfin : ∀ c, ∫⁻ ω, ⨆ s : Icc (0 : ℝ≥0) T, ENNReal.ofReal (Real.exp (c * S.M s ω)) ∂P ≠ ⊤ :=
    fun c => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (exp_sup_bound m P S hS c T)
  set Sp : ℝ → Ω → ℝ≥0∞ := fun c ω => ⨆ s : Icc (0 : ℝ≥0) T, ENNReal.ofReal (Real.exp (c * S.M s ω))
    with hSp
  set c1 := ENNReal.ofReal (2 * x ^ 2)
  set c2 := ENNReal.ofReal (x ^ 2 * Real.exp (2 * (Real.log (max (a 0) (a 1) / x) + m.δ * T + smax m * T / 2)))
  have hD : ∀ ω, Dsq m S a x T ω = c1 * Sp 2 ω + c2 * (Sp 4 ω + Sp (-4) ω) := fun ω => rfl
  simp_rw [hD]
  have e1 : ∫⁻ ω, c1 * Sp 2 ω + c2 * (Sp 4 ω + Sp (-4) ω) ∂P = ∫⁻ ω, c1 * Sp 2 ω ∂P +
      ∫⁻ ω, c2 * (Sp 4 ω + Sp (-4) ω) ∂P :=
    lintegral_add_left ((supE_meas hR 2 T).const_mul _) _
  have e2 : ∫⁻ ω, c1 * Sp 2 ω ∂P = c1 * ∫⁻ ω, Sp 2 ω ∂P :=
    lintegral_const_mul (f := fun ω => Sp 2 ω) _ (supE_meas hR 2 T)
  have e3 : ∫⁻ ω, c2 * (Sp 4 ω + Sp (-4) ω) ∂P = c2 * ∫⁻ ω, (Sp 4 ω + Sp (-4) ω) ∂P :=
    lintegral_const_mul (f := fun ω => Sp 4 ω + Sp (-4) ω) _
      ((supE_meas hR 4 T).add (supE_meas hR (-4) T))
  have e4 : ∫⁻ ω, (Sp 4 ω + Sp (-4) ω) ∂P = ∫⁻ ω, Sp 4 ω ∂P + ∫⁻ ω, Sp (-4) ω ∂P :=
    lintegral_add_left (supE_meas hR 4 T) _
  rw [e1, e2, e3, e4]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hSfin 2),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hSfin 4, hSfin (-4)⟩)⟩

/-- a pathwise bound `A ≥ Y_t` on `[0,T]` with `ofReal ((A e^{I_T})^2) ≤ D(ω)` -/
lemma AE_dom (hR : Reg S) (hδ : 0 ≤ m.δ) {a : Fin 2 → ℝ} (ha : ∀ j, 0 < a j) {x : ℝ}
    (hx : 0 < x) (T : ℝ≥0) (ω : Ω) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ t : ℝ≥0, t ≤ T → Y m S x t ω ≤ A) ∧
      ENNReal.ofReal ((A * Real.exp (barrier m S a x T ω)) ^ 2) ≤ Dsq m S a x T ω := by
  obtain ⟨s1, hs1, s2, hs2, hs⟩ := M_extr hR T ω
  refine ⟨x * Real.exp (S.M s1 ω), by positivity, fun t ht => (Y_le_expM m hR hδ hx t ω).trans
    (by gcongr; exact (hs t ⟨zero_le (a := t), ht⟩).2), ?_⟩
  have hE := barrier_exp_le m hR hδ ha hx T ω s2 (fun s hs' => (hs s hs').1)
  have h1 : x * Real.exp (S.M s1 ω) * Real.exp (barrier m S a x T ω) ≤ x * Real.exp (S.M s1 ω) *
      (1 + Real.exp (Real.log (max (a 0) (a 1) / x) + m.δ * T + smax m * T / 2) *
        Real.exp (-S.M s2 ω)) := mul_le_mul_of_nonneg_left hE (by positivity)
  have h0 : 0 ≤ x * Real.exp (S.M s1 ω) * Real.exp (barrier m S a x T ω) := by positivity
  have h2 := (pow_le_pow_left₀ h0 h1 2).trans (sq_dom_alg x (S.M s1 ω) (S.M s2 ω)
    (Real.log (max (a 0) (a 1) / x) + m.δ * T + smax m * T / 2))
  refine (ENNReal.ofReal_le_ofReal h2).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := 2 * x ^ 2) (by positivity),
    ENNReal.ofReal_mul (p := x ^ 2 * Real.exp (2 * (Real.log (max (a 0) (a 1) / x) + m.δ * T
      + smax m * T / 2))) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  have q : ∀ c (s : ℝ≥0), s ∈ Icc (0 : ℝ≥0) T →
      ENNReal.ofReal (Real.exp (c * S.M s ω)) ≤
        ⨆ s : Icc (0 : ℝ≥0) T, ENNReal.ofReal (Real.exp (c * S.M s ω)) := fun c s hs =>
    le_iSup (fun s : Icc (0 : ℝ≥0) T => ENNReal.ofReal (Real.exp (c * S.M s ω))) ⟨s, hs⟩
  unfold Dsq
  gcongr
  · exact q 2 s1 hs1
  · exact q 4 s1 hs1
  · exact q (-4) s2 hs2

lemma Xsq_le_D (hR : Reg S) (hδ : 0 ≤ m.δ) {a : Fin 2 → ℝ} (ha : ∀ j, 0 < a j) {x : ℝ}
    (hx : 0 < x) (hbI : IsControl S (barrier m S a x)) (T : ℝ≥0) (ω : Ω) (t : ℝ≥0) (ht : t ≤ T) :
    ENNReal.ofReal (X m S x (barrier m S a x) t ω ^ 2) ≤ Dsq m S a x T ω := by
  obtain ⟨A, hA0, hYA, hD⟩ := AE_dom m hR hδ ha hx T ω
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hD
  rw [X_eq m x _ t ω]
  have h0 : 0 ≤ Y m S x t ω * Real.exp (barrier m S a x t ω) :=
    mul_nonneg (Y_pos m x hx t ω).le (Real.exp_pos _).le
  exact pow_le_pow_left₀ h0 (mul_le_mul (hYA t ht) (Real.exp_le_exp.2 (hbI.2.2.1 ω ht))
    (Real.exp_pos _).le hA0) 2

/-- generic dominated convergence for left Riemann sums along `ω` -/
lemma riemann_conv_gen (T : ℝ) (hT : 0 < T) (g : ℝ → Ω → ℝ≥0∞) (hgm : ∀ t, Measurable (g t))
    (hcont : ∀ ω, ∀ᵐ t ∂(volume.restrict (Ico 0 T)), ContinuousWithinAt (fun s => g s ω) (Iic t) t)
    (D0 : Ω → ℝ≥0∞) (hD0m : Measurable D0) (hD0fin : ∫⁻ ω, D0 ω ∂P ≠ ⊤)
    (hD0 : ∀ ω, ∀ t ∈ Ico 0 T, g t ω ≤ D0 ω)
    (V : Ω → ℝ≥0∞) (hVm : Measurable V) (hV1 : ∀ ω, V ω ≤ 1) :
    Tendsto (fun N : ℕ => ∫⁻ ω, V ω * ∑ k ∈ Finset.range N,
      ENNReal.ofReal (T / N) * g (T * k / N) ω ∂P) atTop
      (𝓝 (∫⁻ ω, V ω * (∫⁻ t in Ico 0 T, g t ω) ∂P)) := by
  have hFm : ∀ N : ℕ, Measurable fun ω => V ω * ∑ k ∈ Finset.range N,
      ENNReal.ofReal (T / N) * g (T * k / N) ω := fun N =>
    hVm.mul (Finset.measurable_sum _ fun k _ => measurable_const.mul (hgm _))
  have hbd : ∀ (N : ℕ) ω, V ω * ∑ k ∈ Finset.range N, ENNReal.ofReal (T / N) * g (T * k / N) ω ≤
      ENNReal.ofReal T * D0 ω := by
    intro N ω
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp
    have hNr : (0 : ℝ) < N := by exact_mod_cast hpos
    calc _ ≤ 1 * ∑ k ∈ Finset.range N, ENNReal.ofReal (T / N) * D0 ω := by
          gcongr with k hk
          · exact hV1 ω
          · refine hD0 ω _ ⟨by positivity, ?_⟩
            rw [div_lt_iff₀ hNr]
            have : (k : ℝ) < N := by exact_mod_cast Finset.mem_range.1 hk
            nlinarith
      _ = ENNReal.ofReal T * D0 ω := by
          rw [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
  have hfin : ∫⁻ ω, ENNReal.ofReal T * D0 ω ∂P ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD0fin
  have hae : ∀ᵐ ω ∂P, D0 ω < ⊤ := ae_lt_top hD0m hD0fin
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => V ω * ∑ k ∈ Finset.range N,
      ENNReal.ofReal (T / N) * g (T * k / N) ω) atTop (𝓝 (V ω * ∫⁻ t in Ico 0 T, g t ω)) := by
    filter_upwards [hae] with ω hω
    have h := riemann_left_conv T hT (fun s => g s ω) (D0 ω) hω.ne (hD0 ω) (hcont ω)
    exact ENNReal.Tendsto.const_mul h (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (hV1 ω)))
  exact tendsto_lintegral_of_dominated_convergence _ hFm (fun N => ae_of_all _ (hbd N)) hfin hlim

end CV2

section GE1

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma path_ae2 (hR : Reg S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ) (ω : Ω) (T : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Ico 0 T)), ContinuousWithinAt (fun s : ℝ => ENNReal.ofReal
      (Real.exp (-m.ρ * s) * X m S x I s.toNNReal ω ^ 2)) (Iic t) t := by
  have hmono : MonotoneOn (fun s : ℝ => I s.toNNReal ω) univ := fun a _ b _ hab =>
    hI.2.2.1 ω (Real.toNNReal_le_toNNReal hab)
  have hJc := hmono.countable_not_continuousWithinAt_Iio
  have hbad : ∀ᵐ t ∂volume, t ∉
      {t ∈ univ | ¬ContinuousWithinAt (fun s : ℝ => I s.toNNReal ω) (univ ∩ Iio t) t} :=
    hJc.measure_zero volume |> measure_eq_zero_iff_ae_notMem.1
  filter_upwards [ae_restrict_of_ae hbad] with t ht
  simp only [mem_setOf_eq, mem_univ, true_and, not_not] at ht
  refine ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt ?_
  exact ((by fun_prop : Continuous fun s : ℝ => Real.exp (-m.ρ * s)).continuousWithinAt).mul
    ((X_cwa m hR x ω t ht).pow 2)

lemma xsq_fatou (hS : IsSetting m P S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ)
    (V : Ω → ℝ) (hVm : Measurable V) (T : ℝ) (hT : 0 < T) :
    ∫⁻ ω, ENNReal.ofReal (V ω) * (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
      X m S x I t.toNNReal ω ^ 2)) ∂P ≤
    liminf (fun N : ℕ => ∫⁻ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
      ENNReal.ofReal (T / N) * ENNReal.ofReal (Real.exp (-m.ρ * (T * k / N)) *
        X m S x I (T * k / N).toNNReal ω ^ 2) ∂P) atTop := by
  have hR := reg_of m P S hS
  have hXm : ∀ t, Measurable (X m S x I t) := fun t =>
    (X_adapt m hS x I hI.1 t).mono (S.ℱ.le t) le_rfl
  calc ∫⁻ ω, ENNReal.ofReal (V ω) * (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        X m S x I t.toNNReal ω ^ 2)) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (V ω) * liminf (fun N : ℕ => ∑ k ∈ Finset.range N,
          ENNReal.ofReal (T / N) * ENNReal.ofReal (Real.exp (-m.ρ * (T * k / N)) *
            X m S x I (T * k / N).toNNReal ω ^ 2)) atTop ∂P := by
        refine lintegral_mono fun ω => ?_
        gcongr
        exact riemann_fatou T hT _ (path_ae2 m hR hI x ω T)
    _ = ∫⁻ ω, liminf (fun N : ℕ => ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
          ENNReal.ofReal (T / N) * ENNReal.ofReal (Real.exp (-m.ρ * (T * k / N)) *
            X m S x I (T * k / N).toNNReal ω ^ 2)) atTop ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    _ ≤ _ := by
        refine lintegral_liminf_le' fun N => Measurable.aemeasurable ?_
        refine hVm.ennreal_ofReal.mul (Finset.measurable_sum _ fun k _ => ?_)
        exact measurable_const.mul ((measurable_const.mul ((hXm _).pow_const 2)).ennreal_ofReal)

lemma ctrl_path (hS : IsSetting m P S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ) (hx : 0 ≤ x)
    (T : ℝ≥0) (N : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.range N, ENNReal.ofReal (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) *
        Y m S x (T * (k + 1) / N) ω * (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) =
      ∑ k ∈ Finset.range N, ENNReal.ofReal ((fun t : ℝ => Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω)
        ((T : ℝ) * (k + 1) / N)) * expMeasure I ω (Ioc ((T : ℝ) * k / N) ((T : ℝ) * (k + 1) / N)) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have hY : 0 ≤ Y m S x (T * (k + 1) / N) ω := by unfold Y; positivity
  have hd : 0 ≤ Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω) := by
    have : Real.exp (I (T * k / N) ω) ≤ Real.exp (I (T * (k + 1) / N) ω) :=
      Real.exp_le_exp.2 (hI.2.2.1 ω (by gcongr; simp))
    linarith
  have e1 : ((T : ℝ) * k / N) = ((T * k / N : ℝ≥0) : ℝ) := by push_cast; ring
  have e2 : ((T : ℝ) * (k + 1) / N) = ((T * (k + 1) / N : ℝ≥0) : ℝ) := by push_cast; ring
  rw [mu_Ioc hI ω, e1, e2, F_coe, F_coe]
  dsimp only
  rw [Real.toNNReal_coe, ← ENNReal.ofReal_mul (by positivity)]

lemma ctrl_fatou (hS : IsSetting m P S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ) (hx : 0 ≤ x)
    (V : Ω → ℝ) (hV0 : ∀ ω, 0 ≤ V ω) (hVm : Measurable V) (T : ℝ≥0) (hT : 0 < (T : ℝ)) :
    ∫⁻ ω, ENNReal.ofReal (V ω) * ∫⁻ t in Ioc (0 : ℝ) T,
      ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω) ∂P ≤
    liminf (fun N : ℕ => ∫⁻ ω, ENNReal.ofReal (V ω * ∑ k ∈ Finset.range N,
      Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) ∂P) atTop := by
  have hR := reg_of m P S hS
  have hIm : ∀ t, Measurable (I t) := fun t => (hI.1 t).mono (S.ℱ.le t) le_rfl
  have hYm : ∀ u, Measurable (Y m S x u) := fun u =>
    (Y_meas m hR x).comp (f := fun ω => (u, ω)) (measurable_const.prodMk measurable_id)
  have hterm : ∀ (N k : ℕ) ω, 0 ≤ Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) *
      Y m S x (T * (k + 1) / N) ω * (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω)) := by
    intro N k ω
    have hY : 0 ≤ Y m S x (T * (k + 1) / N) ω := by unfold Y; positivity
    have : Real.exp (I (T * k / N) ω) ≤ Real.exp (I (T * (k + 1) / N) ω) :=
      Real.exp_le_exp.2 (hI.2.2.1 ω (by gcongr; simp))
    have h2 : 0 ≤ Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω) := by linarith
    positivity
  have hpt : ∀ (N : ℕ) ω, ENNReal.ofReal (V ω * ∑ k ∈ Finset.range N,
      Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) =
      ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N, ENNReal.ofReal ((fun t : ℝ =>
        Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ((T : ℝ) * (k + 1) / N)) *
          expMeasure I ω (Ioc ((T : ℝ) * k / N) ((T : ℝ) * (k + 1) / N)) := by
    intro N ω
    rw [ENNReal.ofReal_mul (hV0 ω), ENNReal.ofReal_sum_of_nonneg (fun k _ => hterm N k ω),
      ctrl_path m hS hI x hx T N ω]
  have hlim : ∀ ω, Tendsto (fun N : ℕ => ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
      ENNReal.ofReal ((fun t : ℝ => Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ((T : ℝ) * (k + 1) / N)) *
        expMeasure I ω (Ioc ((T : ℝ) * k / N) ((T : ℝ) * (k + 1) / N))) atTop
      (𝓝 (ENNReal.ofReal (V ω) * ∫⁻ t in Ioc (0 : ℝ) T,
        ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω))) := by
    intro ω
    haveI : IsFiniteMeasureOnCompacts (expMeasure I ω) := by rw [expMeasure_eq hI ω]; infer_instance
    have hc : Continuous fun t : ℝ => Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω :=
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-m.ρ * t)).mul
        ((Y_cont m hR x ω).comp continuous_real_toNNReal)
    obtain ⟨Cb, hCb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hc.continuousOn
    have h := riemann_right_conv (expMeasure I ω) (fun t : ℝ => Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω)
      (fun t => by have : 0 ≤ Y m S x t.toNNReal ω := (by unfold Y; positivity); positivity)
      T hT Cb (fun t ht => le_trans (le_abs_self _) (by
        have := hCb t (Ioc_subset_Icc_self ht); rwa [Real.norm_eq_abs] at this))
      (fun t _ => hc.continuousWithinAt)
    exact ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  calc _ = ∫⁻ ω, liminf (fun N : ℕ => ENNReal.ofReal (V ω * ∑ k ∈ Finset.range N,
      Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω)))) atTop ∂P := by
        refine lintegral_congr fun ω => ?_
        simp_rw [hpt]
        exact (hlim ω).liminf_eq.symm
    _ ≤ _ := by
        refine lintegral_liminf_le' fun N => Measurable.aemeasurable ?_
        refine (hVm.mul (Finset.measurable_sum _ fun k _ => ?_)).ennreal_ofReal
        exact (measurable_const.mul (hYm _)).mul ((hIm _).exp.sub (hIm _).exp)

lemma eta_conv_b (hS : IsSetting m P S) (hδ : 0 ≤ m.δ) (hρ : 0 ≤ m.ρ) {a : Fin 2 → ℝ}
    (ha : ∀ j, 0 < a j) {x : ℝ} (hx : 0 < x) (c : Fin 2 → ℝ)
    (V : Ω → ℝ) (hVm : Measurable V) (hV0 : ∀ ω, 0 ≤ V ω) (hV1 : ∀ ω, V ω ≤ 1)
    (T : ℝ≥0) (hT : 0 < (T : ℝ)) :
    Tendsto (fun N : ℕ => ∫⁻ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
      ENNReal.ofReal ((T : ℝ) / N) * ENNReal.ofReal (Real.exp (-m.ρ * ((T : ℝ) * k / N)) *
        c (S.ε ((T : ℝ) * k / N).toNNReal ω) * X m S x (barrier m S a x) ((T : ℝ) * k / N).toNNReal ω) ∂P)
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (V ω) * (∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal
        (Real.exp (-m.ρ * t) * c (S.ε t.toNNReal ω) * X m S x (barrier m S a x) t.toNNReal ω)) ∂P)) := by
  have := hS.1
  have hR := reg_of m P S hS
  have hbI := MFIrrev.Equilibrium.barrier_isControl m P S hS a x
  have hXm : ∀ t, Measurable (X m S x (barrier m S a x) t) := fun t =>
    (X_adapt m hS x _ hbI.1 t).mono (S.ℱ.le t) le_rfl
  have hεm : ∀ t, Measurable (S.ε t) := fun t => (hR.adapt t).mono (S.ℱ.le t) le_rfl
  set E := |c 0| + |c 1| with hE
  have hE0 : 0 ≤ E := by positivity
  refine riemann_conv_gen (P := P) (T : ℝ) hT
    (fun t ω => ENNReal.ofReal (Real.exp (-m.ρ * t) * c (S.ε t.toNNReal ω) *
      X m S x (barrier m S a x) t.toNNReal ω))
    (fun t => ((measurable_const.mul ((Measurable.of_discrete (f := c)).comp (hεm _))).mul
      (hXm _)).ennreal_ofReal)
    (fun ω => path_ae m hR hbI x c ω T)
    (fun ω => ENNReal.ofReal E * (1 + Dsq m S a x T ω))
    (measurable_const.mul (measurable_const.add (Dsq_meas m hR a x T)))
    ?_ ?_ (fun ω => ENNReal.ofReal (V ω)) (hVm.ennreal_ofReal)
    (fun ω => by rw [ENNReal.ofReal_le_one]; exact hV1 ω)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨?_, Dsq_fin m hS a x T⟩)
    simp
  · intro ω t ht
    have htT : t.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.1]; exact ht.2.le
    have hD := Xsq_le_D m hR hδ ha hx hbI T ω t.toNNReal htT
    have hX0 : 0 ≤ X m S x (barrier m S a x) t.toNNReal ω := by unfold X; positivity
    have he1 : Real.exp (-m.ρ * t) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith [ht.1]
    have he0 := Real.exp_pos (-m.ρ * t)
    have hb := epsG_bdd c (S.ε t.toNNReal ω)
    calc ENNReal.ofReal (Real.exp (-m.ρ * t) * c (S.ε t.toNNReal ω) *
          X m S x (barrier m S a x) t.toNNReal ω)
        ≤ ENNReal.ofReal (E * (1 + X m S x (barrier m S a x) t.toNNReal ω ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : c (S.ε t.toNNReal ω) ≤ E := le_trans (le_abs_self _) hb
          have h2 : X m S x (barrier m S a x) t.toNNReal ω ≤ 1 + X m S x (barrier m S a x) t.toNNReal ω ^ 2 := by
            nlinarith [sq_nonneg (X m S x (barrier m S a x) t.toNNReal ω - 1)]
          calc Real.exp (-m.ρ * t) * c (S.ε t.toNNReal ω) * X m S x (barrier m S a x) t.toNNReal ω
              ≤ Real.exp (-m.ρ * t) * |c (S.ε t.toNNReal ω)| * X m S x (barrier m S a x) t.toNNReal ω := by
                gcongr; exact le_abs_self _
            _ ≤ 1 * E * (1 + X m S x (barrier m S a x) t.toNNReal ω ^ 2) := by
                gcongr
            _ = E * (1 + X m S x (barrier m S a x) t.toNNReal ω ^ 2) := by ring
      _ = ENNReal.ofReal E * (1 + ENNReal.ofReal (X m S x (barrier m S a x) t.toNNReal ω ^ 2)) := by
          rw [ENNReal.ofReal_mul hE0, ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal E * (1 + Dsq m S a x T ω) := by gcongr

lemma err0_b (hS : IsSetting m P S) {a : Fin 2 → ℝ} (ha : ∀ j, 0 < a j) {x : ℝ} (hx : 0 < x)
    (ω : Ω) : (x * (Real.exp (barrier m S a x 0 ω) - 1)) *
      max (X m S x (barrier m S a x) 0 ω - a (S.ε 0 ω)) 0 = 0 := by
  have hR := reg_of m P S hS
  rcases eq_or_lt_of_le (barrier_nonneg' m a x 0 ω) with h0 | hpos
  · rw [← h0]; simp
  · have hb : barrier m S a x 0 ω = gB m S a x 0 ω := by
      rw [barrier_zero_eq m hR a x ω] at hpos ⊢
      rcases le_total (gB m S a x 0 ω) 0 with h | h
      · rw [max_eq_left h] at hpos; exact absurd hpos (lt_irrefl _)
      · exact max_eq_right h
    have : X m S x (barrier m S a x) 0 ω = a (S.ε 0 ω) := by
      rw [X_eq, hb, Y_exp_gB m ha hx 0 ω]
    rw [this]; simp

lemma w_flat_eq {w : ℝ → Fin 2 → ℝ} (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    {a : Fin 2 → ℝ}
    (hw_flat : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → deriv (fun z => w z j) y = m.κ)
    (j : Fin 2) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ a j) :
    w v j - w u j = m.κ * (v - u) := by
  have hc : ContinuousOn (fun y => w y j) (Icc u v) :=
    (hw_smooth j).continuousOn.mono fun y hy => le_trans hu.le hy.1
  have hd : ∀ y ∈ Ioo u v, HasDerivAt (fun z => w z j) m.κ y := by
    intro y hy
    have hy0 : 0 < y := hu.trans hy.1
    have hdiff : DifferentiableAt ℝ (fun z => w z j) y :=
      ((hw_smooth j).differentiableOn (by norm_num)).differentiableAt (Ici_mem_nhds hy0)
    rw [← hw_flat j y hy0 (hy.2.le.trans hv)]
    exact hdiff.hasDerivAt
  have := constant_of_derivWithin_zero (f := fun y => w y j - m.κ * y) (a := u) (b := v)
  rcases eq_or_lt_of_le huv with h | h
  · subst h; ring
  · obtain ⟨c, hc', hcv⟩ := exists_hasDerivAt_eq_slope (fun z => w z j) (fun _ => m.κ) h hc hd
    rw [eq_div_iff (by linarith)] at hcv
    linarith

end GE1

section GE2

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma K2pt_ge (hS : IsSetting m P S) (hρ : 0 ≤ m.ρ) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I)
    (x : ℝ) (hx : 0 ≤ x) (i : Fin 2) (Q : Fin 2 → ℝ) (hη : ∀ j, 0 ≤ eta m Q j)
    (hX2 : ∀ s : ℝ≥0, Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      X m S x I s ω ^ 2) P) (s : ℝ≥0) (r : ℝ) (hr : 0 ≤ r) (h : ℝ) (hh : 0 ≤ h) (n : ℝ) (hn : 1 ≤ n)
    (e C : ℝ) (he : 0 ≤ e) (hC : 0 ≤ C) :
    -(h * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
          (Real.exp (-m.ρ * r) * eta m Q (S.ε s ω) * X m S x I s ω) ∂P)
      + m.c * (h * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
          (Real.exp (-m.ρ * r) * X m S x I s ω ^ 2) ∂P)
      - e * (h * 1)
      - e * (h * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
          (Real.exp (-m.ρ * r) * X m S x I s ω ^ 2) ∂P)
      - 2 * C * (h * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
          (Real.exp (-m.ρ * r) * (if n < X m S x I s ω then X m S x I s ω ^ 2 else 0)) ∂P)
    ≤ -h * ∫ ω, (Real.exp (-m.ρ * r) * (if S.ε 0 ω = i then (1 : ℝ) else 0)) *
        (eta m Q (S.ε s ω) * X m S x I s ω - m.c * X m S x I s ω ^ 2) ∂P
      - e * h * ∫ ω, (Real.exp (-m.ρ * r) * (if S.ε 0 ω = i then (1 : ℝ) else 0)) *
        (1 + X m S x I s ω ^ 2) ∂P
      - C * h * ∫ ω, (if n < X m S x I s ω then (Real.exp (-m.ρ * r) *
        (if S.ε 0 ω = i then (1 : ℝ) else 0)) * (1 + X m S x I s ω ^ 2) else 0) ∂P := by
  have := hS.1
  have hR := reg_of m P S hS
  have hXm : Measurable (X m S x I s) := (X_adapt m hS x I hI.1 s).mono (S.ℱ.le s) le_rfl
  have hεm : Measurable (S.ε s) := (hR.adapt s).mono (S.ℱ.le s) le_rfl
  have h1m : Measurable fun ω => if S.ε 0 ω = i then (1 : ℝ) else 0 :=
    (ind_meas hR i).mono (S.ℱ.le 0) le_rfl
  have hηm : Measurable fun ω => eta m Q (S.ε s ω) := (Measurable.of_discrete (f := eta m Q)).comp hεm
  set ek := Real.exp (-m.ρ * r) with hek
  have hek0 : 0 < ek := Real.exp_pos _
  have hek1 : ek ≤ 1 := by rw [hek, Real.exp_le_one_iff]; nlinarith
  have hX0 : ∀ ω, 0 ≤ X m S x I s ω := fun ω => by unfold X; positivity
  set E := |eta m Q 0| + |eta m Q 1|
  have iX1 := int_X1 i _ hXm (hX2 s) hR
  have iB : Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) * (ek * X m S x I s ω ^ 2)) P :=
    ((hX2 s).const_mul ek).congr (Eventually.of_forall fun ω => by simp only; ring)
  have iA : Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (ek * eta m Q (S.ε s ω) * X m S x I s ω)) P := by
    refine Integrable.mono' (iX1.const_mul (ek * E)) (h1m.mul ((measurable_const.mul hηm).mul
      hXm)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have h0 := ind_nn (S := S) i ω
    have hb := epsG_bdd (eta m Q) (S.ε s ω)
    have hηn := hη (S.ε s ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hX0 ω; positivity)]
    have := hX0 ω
    calc (if S.ε 0 ω = i then (1 : ℝ) else 0) * (ek * eta m Q (S.ε s ω) * X m S x I s ω)
        = ek * eta m Q (S.ε s ω) * ((if S.ε 0 ω = i then (1 : ℝ) else 0) * X m S x I s ω) := by ring
      _ ≤ ek * E * ((if S.ε 0 ω = i then (1 : ℝ) else 0) * X m S x I s ω) := by
          gcongr; exact le_trans (le_abs_self _) hb
  have iO := ind_integrable hR i (P := P) ek
  have iT : Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (ek * (if n < X m S x I s ω then X m S x I s ω ^ 2 else 0))) P := by
    refine Integrable.mono' iB (h1m.mul (measurable_const.mul (Measurable.ite
      (measurableSet_lt measurable_const hXm) (hXm.pow_const 2) measurable_const))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have h0 := ind_nn (S := S) i ω
    rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hek0.le) h0
    split_ifs <;> nlinarith [sq_nonneg (X m S x I s ω)]
  have e1 : ∫ ω, (ek * (if S.ε 0 ω = i then (1 : ℝ) else 0)) *
      (eta m Q (S.ε s ω) * X m S x I s ω - m.c * X m S x I s ω ^ 2) ∂P =
      ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * (ek * eta m Q (S.ε s ω) * X m S x I s ω) ∂P
      - m.c * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * (ek * X m S x I s ω ^ 2) ∂P := by
    rw [← integral_const_mul, ← integral_sub iA (iB.const_mul _)]
    congr 1; funext ω; ring
  have e2 : ∫ ω, (ek * (if S.ε 0 ω = i then (1 : ℝ) else 0)) * (1 + X m S x I s ω ^ 2) ∂P =
      ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * ek ∂P
      + ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * (ek * X m S x I s ω ^ 2) ∂P := by
    rw [← integral_add iO iB]
    congr 1; funext ω; ring
  have hO1 : ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * ek ∂P ≤ 1 := by
    rw [integral_mul_const, ind_int_eq' hR i]
    have : (P (S.ε 0 ⁻¹' {i})).toReal ≤ 1 := by
      have := prob_le_one (μ := P) (s := S.ε 0 ⁻¹' {i})
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    nlinarith [ENNReal.toReal_nonneg (a := P (S.ε 0 ⁻¹' {i}))]
  have e3 : ∫ ω, (if n < X m S x I s ω then (ek * (if S.ε 0 ω = i then (1 : ℝ) else 0)) *
      (1 + X m S x I s ω ^ 2) else 0) ∂P ≤
      2 * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (ek * (if n < X m S x I s ω then X m S x I s ω ^ 2 else 0)) ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) (iT.const_mul 2)
      (Eventually.of_forall fun ω => ?_)
    · have h0 := ind_nn (S := S) i ω
      simp only [Pi.zero_apply]
      split_ifs <;> positivity
    · have h0 := ind_nn (S := S) i ω
      simp only
      by_cases hX : n < X m S x I s ω
      · simp only [hX, if_true]
        have : 1 ≤ X m S x I s ω ^ 2 := by nlinarith
        have h2 : 0 ≤ ek * (if S.ε 0 ω = i then (1 : ℝ) else 0) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this h2]
      · simp only [hX, if_false]; simp
  rw [e1, e2]
  have hCh : 0 ≤ C * h := mul_nonneg hC hh
  have k3 := mul_le_mul_of_nonneg_left e3 hCh
  have k4 := mul_le_mul_of_nonneg_left hO1 (mul_nonneg he hh)
  nlinarith [k3, k4]

end GE2

section GE3

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma msd_aux (c v g : ℝ) (hc : 0 < c) : c * (v - g / c) = c * v - g := by
  field_simp

lemma mdl_aux (B g : ℝ) (hB : 0 ≤ B) (hg : 0 ≤ g) : B * (g / (B + 1)) ≤ g := by
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith

theorem vge_key (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ)
    (hS : IsSetting m P S) (Q : Fin 2 → ℝ) (hη : ∀ j, 0 ≤ eta m Q j) (w : ℝ → Fin 2 → ℝ)
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_growth : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (hw_deriv : ∀ j, ∀ y : ℝ, 0 < y → deriv (fun z => w z j) y ≤ m.κ)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (hw_eq : ∀ j, ∀ y : ℝ, 0 < y → a j ≤ y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 = 0)
    (hw_flat : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → deriv (fun z => w z j) y = m.κ)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) (I : ℝ≥0 → Ω → ℝ) (hI : IsControl S I)
    (hXa : ∀ t ω, a (S.ε t ω) ≤ X m S x I t ω)
    (hX2' : ∀ s : ℝ≥0, ∫⁻ ω, ENNReal.ofReal ((if S.ε 0 ω = i then (1 : ℝ) else 0) *
      X m S x I s ω ^ 2) ∂P ≠ ⊤)
    (T : ℝ≥0) (hT : 0 < (T : ℝ))
    (hinit0 : ∀ ω, (x * (Real.exp (I 0 ω) - 1)) * max (X m S x I 0 ω - a (S.ε 0 ω)) 0 = 0)
    (herr : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ∫ ω, (if S.ε 0 ω = i then (1:ℝ) else 0) *
      (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω)) *
          max (X m S x I (T * (k + 1) / N) ω - a (S.ε (T * (k + 1) / N) ω)) 0) ∂P) atTop (𝓝 0))
    (heta : Tendsto (fun N : ℕ => ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      ∑ k ∈ Finset.range N, ENNReal.ofReal ((T : ℝ) / N) * ENNReal.ofReal
        (Real.exp (-m.ρ * ((T : ℝ) * k / N)) * eta m Q (S.ε ((T : ℝ) * k / N).toNNReal ω) *
          X m S x I ((T : ℝ) * k / N).toNNReal ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) * eta m Q (S.ε t.toNNReal ω) *
          X m S x I t.toNNReal ω)) ∂P)))
    (hLAη : ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) * eta m Q (S.ε t.toNNReal ω) *
        X m S x I t.toNNReal ω)) ∂P ≠ ⊤)
    (hLAX : ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)) ∂P ≠ ⊤)
    (hLC : ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) * ∫⁻ t in Ioc (0 : ℝ) T,
      ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω) ∂P ≠ ⊤) :
      (P (S.ε 0 ⁻¹' {i})).toReal * w x i
      + m.κ * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * (x * (Real.exp (I 0 ω) - 1)) ∂P
      + m.κ * (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) * ∫⁻ t in Ioc (0 : ℝ) T,
          ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω) ∂P).toReal
      - (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
          (∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) * eta m Q (S.ε t.toNNReal ω) *
            X m S x I t.toNNReal ω)) ∂P).toReal
      + m.c * (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
          (∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) *
            X m S x I t.toNNReal ω ^ 2)) ∂P).toReal ≤
    ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (Real.exp (-m.ρ * T) * w (X m S x I T ω) (S.ε T ω)) ∂P := by
  have := hS.1
  have hR := reg_of m P S hS
  have h1m := ind_meas hR i
  have h1m' : Measurable fun ω => if S.ε 0 ω = i then (1 : ℝ) else 0 := h1m.mono (S.ℱ.le 0) le_rfl
  have hXm : ∀ t, Measurable (X m S x I t) := fun t =>
    (X_adapt m hS x I hI.1 t).mono (S.ℱ.le t) le_rfl
  have hX2 : ∀ s : ℝ≥0, Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      X m S x I s ω ^ 2) P := fun s =>
    (lintegral_ofReal_ne_top_iff_integrable (h1m'.mul ((hXm s).pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun ω => mul_nonneg (ind_nn i ω) (sq_nonneg _))).1 (hX2' s)
  obtain ⟨B, C, hB0, hC0, hCv⟩ := MFIrrev.Equilibrium.verif_discrete_ge m hδ hσ hp hρ hc hκ P S hS Q w
    hw_smooth hw_growth a ha hw_eq hw_flat hw_deriv x hx i I hI hXa hX2
  obtain ⟨Eη, hEη⟩ : ∃ v, v = (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) * eta m Q (S.ε t.toNNReal ω) *
        X m S x I t.toNNReal ω)) ∂P).toReal := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ v, v = (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) *
        X m S x I t.toNNReal ω ^ 2)) ∂P).toReal := ⟨_, rfl⟩
  obtain ⟨Ct, hCt⟩ : ∃ v, v = (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω)
        ∂(expMeasure I ω) ∂P).toReal := ⟨_, rfl⟩
  rw [← hEη, ← hGd, ← hCt]
  have hG0 : 0 ≤ G := hGd ▸ ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨γ, hγ⟩ : ∃ g : ℝ, g = ε / 6 := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  -- tail level
  have htl := tail_lim m hS hI x i T hLAX
  obtain ⟨r, hr2, hr1⟩ := ((htl.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2
    (show 0 < γ / (16 * C + 1) by positivity)))).and (eventually_ge_atTop 1)).exists
  obtain ⟨n, hn⟩ : ∃ v : ℝ, v = 2 * (r : ℝ) := ⟨_, rfl⟩
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hn1 : 1 ≤ n := by rw [hn]; linarith
  have hn0 : 0 < n := by linarith
  obtain ⟨e, he⟩ : ∃ v : ℝ, v = γ / (T + 2 * G + 1) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; have := T.2; positivity
  obtain ⟨h0, hh0, hv⟩ := hCv n hn0 e he0
  obtain ⟨μ, hμ⟩ : ∃ v : ℝ, v = min (γ / (m.c * G + 1)) 1 := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; exact lt_min (by positivity) one_pos
  have ia := fun (s : ℝ≥0) (r : ℝ) => int_a m hS hI x hx.le i Q hη hX2 s r
  have ib := fun (s : ℝ≥0) (r : ℝ) => int_b m hS hI x i hX2 s r
  have it := fun (s : ℝ≥0) (r : ℝ) => int_t m hS hI x i hX2 n s r
  -- η sums converge
  have evη : ∀ᶠ N : ℕ in atTop, (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      ∑ k ∈ Finset.range N, ENNReal.ofReal ((T : ℝ) / N) * ENNReal.ofReal
        (Real.exp (-m.ρ * ((T : ℝ) * k / N)) * eta m Q (S.ε ((T : ℝ) * k / N).toNNReal ω) *
          X m S x I ((T : ℝ) * k / N).toNNReal ω) ∂P).toReal ≤ Eη + γ := by
    have h := (ENNReal.tendsto_toReal hLAη).comp heta
    rw [← hEη] at h
    filter_upwards [h.eventually (Iio_mem_nhds (by linarith : Eη < Eη + γ))] with N hN
    exact hN.le
  -- X² sums: Fatou
  have hufin : ∀ N : ℕ, (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      ∑ k ∈ Finset.range N, ENNReal.ofReal ((T : ℝ) / N) * ENNReal.ofReal
        (Real.exp (-m.ρ * ((T : ℝ) * k / N)) * X m S x I ((T : ℝ) * k / N).toNNReal ω ^ 2) ∂P) ≠ ⊤ :=
    fun N => sum_fin _ (ind_nn i) h1m' (fun k ω => Real.exp (-m.ρ * ((T : ℝ) * k / N)) *
      X m S x I ((T : ℝ) * k / N).toNNReal ω ^ 2)
      (fun k => (ib _ _).2.2) (fun k => (ib _ _).2.1) (fun k => (ib _ _).1) _ N
  have evX : ∀ᶠ N : ℕ in atTop, G - γ / m.c ≤ (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      ∑ k ∈ Finset.range N, ENNReal.ofReal ((T : ℝ) / N) * ENNReal.ofReal
        (Real.exp (-m.ρ * ((T : ℝ) * k / N)) * X m S x I ((T : ℝ) * k / N).toNNReal ω ^ 2) ∂P).toReal := by
    by_cases hpos : G - γ / m.c ≤ 0
    · exact Eventually.of_forall fun N => le_trans hpos ENNReal.toReal_nonneg
    · push Not at hpos
      have hlt : ENNReal.ofReal (G - γ / m.c) < liminf (fun N : ℕ => ∫⁻ ω,
          ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
          ∑ k ∈ Finset.range N, ENNReal.ofReal ((T : ℝ) / N) * ENNReal.ofReal
            (Real.exp (-m.ρ * ((T : ℝ) * k / N)) * X m S x I ((T : ℝ) * k / N).toNNReal ω ^ 2) ∂P) atTop := by
        refine lt_of_lt_of_le ?_ (xsq_fatou m hS hI x _ h1m' T hT)
        rw [← ENNReal.ofReal_toReal hLAX, ← hGd]
        have : 0 < γ / m.c := by positivity
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      filter_upwards [eventually_lt_of_lt_liminf hlt] with N hN
      rw [← ENNReal.toReal_ofReal hpos.le]
      exact ENNReal.toReal_mono (hufin N) hN.le
  -- control sums: Fatou
  have hle : ∀ (N k : ℕ), (T * k / N : ℝ≥0) ≤ T * (k + 1) / N := fun N k => by gcongr; simp
  have hci := fun (N k : ℕ) => ctrl_int m hS hρ.le hI x hx.le i hX2 (T * k / N) (T * (k + 1) / N) (hle N k)
  have hCSeq : ∀ N : ℕ, ∑ k ∈ Finset.range N, ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
          (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) ∂P =
      ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * ∑ k ∈ Finset.range N,
        Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
          (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω)) ∂P := by
    intro N
    rw [← integral_finset_sum _ fun k _ => (hci N k).1]
    congr 1; funext ω; rw [Finset.mul_sum]
  have evC : ∀ᶠ N : ℕ in atTop, Ct - γ / m.κ ≤ ∑ k ∈ Finset.range N, ∫ ω,
      (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
          (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) ∂P := by
    have hnn : ∀ N : ℕ, ∀ ω, 0 ≤ (if S.ε 0 ω = i then (1 : ℝ) else 0) * ∑ k ∈ Finset.range N,
        Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
          (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω)) := fun N ω =>
      mul_nonneg (ind_nn i ω) (Finset.sum_nonneg fun k _ => (hci N k).2.1 ω)
    have hint : ∀ N : ℕ, Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        ∑ k ∈ Finset.range N, Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) *
          Y m S x (T * (k + 1) / N) ω *
          (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) P := by
      intro N
      have e : (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
          ∑ k ∈ Finset.range N, Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) *
            Y m S x (T * (k + 1) / N) ω *
            (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) =
          fun ω => ∑ k ∈ Finset.range N, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
            (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
            (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) := by
        funext ω; rw [Finset.mul_sum]
      rw [e]
      exact integrable_finset_sum _ fun k _ => (hci N k).1
    by_cases hpos : Ct - γ / m.κ ≤ 0
    · refine Eventually.of_forall fun N => le_trans hpos ?_
      rw [hCSeq N]; exact integral_nonneg (hnn N)
    · push Not at hpos
      have hlt : ENNReal.ofReal (Ct - γ / m.κ) < liminf (fun N : ℕ => ∫⁻ ω,
          ENNReal.ofReal ((if S.ε 0 ω = i then (1 : ℝ) else 0) * ∑ k ∈ Finset.range N,
            Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
              (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) ∂P) atTop := by
        refine lt_of_lt_of_le ?_ (ctrl_fatou m hS hI x hx.le _ (ind_nn i) h1m' T hT)
        rw [← ENNReal.ofReal_toReal hLC, ← hCt]
        have : 0 < γ / m.κ := by positivity
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      filter_upwards [eventually_lt_of_lt_liminf hlt] with N hN
      rw [hCSeq N]
      rw [← ofReal_integral_eq_lintegral_ofReal (hint N) (Eventually.of_forall (hnn N))] at hN
      exact ((ENNReal.ofReal_lt_ofReal_iff' ).1 hN).1.le
  -- error sums
  have evE : ∀ᶠ N : ℕ in atTop, ∑ k ∈ Finset.range N, ∫ ω, (if S.ε 0 ω = i then (1:ℝ) else 0) *
      (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω)) *
          max (X m S x I (T * (k + 1) / N) ω - a (S.ε (T * (k + 1) / N) ω)) 0) ∂P ≤ γ / (B + 1) :=
    herr.eventually (Iic_mem_nhds (by positivity))
  have ev2 : ∀ᶠ N : ℕ in atTop, (T : ℝ) / N ≤ h0 :=
    (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).eventually (Iic_mem_nhds hh0)
  have ev3 := exp_grid_ev (2 * m.δ + m.ρ) T μ hμ0
  have ev4 := exp_grid_ev (2 * m.δ) T 1 one_pos
  have ev5 := exp_grid_ev m.ρ T 1 one_pos
  obtain ⟨N, hN, hN2, hN3, hN4, hN5, hNη, hNX, hNC, hNE⟩ :=
    ((eventually_gt_atTop 0).and (ev2.and (ev3.and (ev4.and (ev5.and (evη.and (evX.and
      (evC.and evE)))))))).exists
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hv' := hv T N hT hN (by rw [grid_h]; exact hN2)
  have hie : (∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * ((x * (Real.exp (I 0 ω) - 1)) *
      max (X m S x I 0 ω - a (S.ε 0 ω)) 0) ∂P) = 0 := by
    simp only [hinit0, mul_zero, integral_zero]
  rw [hie] at hv'
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) =>
    K2pt_ge m hS hρ.le hI x hx.le i Q hη hX2 (T * k / N)
      ((T * k / N : ℝ≥0) : ℝ) (NNReal.coe_nonneg _) ((T / N : ℝ≥0) : ℝ) (NNReal.coe_nonneg _) n hn1
      e C he0.le hC0
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum] at hsum hv'
  have hOne : ((T / N : ℝ≥0) : ℝ) * ∑ k ∈ Finset.range N, (1 : ℝ) = T := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, grid_h, mul_one]; field_simp
  have hA : ((T / N : ℝ≥0) : ℝ) * ∑ k ∈ Finset.range N, ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (Real.exp (-m.ρ * ((T * k / N : ℝ≥0) : ℝ)) * eta m Q (S.ε (T * k / N) ω) *
        X m S x I (T * k / N) ω) ∂P =
      (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      ∑ k ∈ Finset.range N, ENNReal.ofReal ((T : ℝ) / N) * ENNReal.ofReal
        (Real.exp (-m.ρ * ((T : ℝ) * k / N)) * eta m Q (S.ε ((T : ℝ) * k / N).toNNReal ω) *
          X m S x I ((T : ℝ) * k / N).toNNReal ω) ∂P).toReal := by
    rw [Finset.mul_sum]
    simp only [grid_h]
    simp only [grid_nn]
    exact sum_conv _ (ind_nn i) h1m' (fun k ω => Real.exp (-m.ρ * ((T : ℝ) * k / N)) *
      eta m Q (S.ε ((T : ℝ) * k / N).toNNReal ω) * X m S x I ((T : ℝ) * k / N).toNNReal ω)
      (fun k => (ia _ _).2.2) (fun k => (ia _ _).2.1) (fun k => (ia _ _).1) _ (by positivity) N
  have hB : ((T / N : ℝ≥0) : ℝ) * ∑ k ∈ Finset.range N, ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (Real.exp (-m.ρ * ((T * k / N : ℝ≥0) : ℝ)) * X m S x I (T * k / N) ω ^ 2) ∂P =
      (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      ∑ k ∈ Finset.range N, ENNReal.ofReal ((T : ℝ) / N) * ENNReal.ofReal
        (Real.exp (-m.ρ * ((T : ℝ) * k / N)) * X m S x I ((T : ℝ) * k / N).toNNReal ω ^ 2) ∂P).toReal := by
    rw [Finset.mul_sum]
    simp only [grid_h]
    simp only [grid_nn]
    exact sum_conv _ (ind_nn i) h1m' (fun k ω => Real.exp (-m.ρ * ((T : ℝ) * k / N)) *
      X m S x I ((T : ℝ) * k / N).toNNReal ω ^ 2)
      (fun k => (ib _ _).2.2) (fun k => (ib _ _).2.1) (fun k => (ib _ _).1) _ (by positivity) N
  have hTt : ((T / N : ℝ≥0) : ℝ) * ∑ k ∈ Finset.range N, ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (Real.exp (-m.ρ * ((T * k / N : ℝ≥0) : ℝ)) * (if n < X m S x I (T * k / N) ω then
        X m S x I (T * k / N) ω ^ 2 else 0)) ∂P =
      (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      ∑ k ∈ Finset.range N, ENNReal.ofReal ((T : ℝ) / N) * ENNReal.ofReal
        (Real.exp (-m.ρ * ((T : ℝ) * k / N)) * (if n < X m S x I ((T : ℝ) * k / N).toNNReal ω then
          X m S x I ((T : ℝ) * k / N).toNNReal ω ^ 2 else 0)) ∂P).toReal := by
    rw [Finset.mul_sum]
    simp only [grid_h]
    simp only [grid_nn]
    exact sum_conv _ (ind_nn i) h1m' (fun k ω => Real.exp (-m.ρ * ((T : ℝ) * k / N)) *
      (if n < X m S x I ((T : ℝ) * k / N).toNNReal ω then
          X m S x I ((T : ℝ) * k / N).toNNReal ω ^ 2 else 0))
      (fun k => (it _ _).2.2) (fun k => (it _ _).2.1) (fun k => (it _ _).1) _ (by positivity) N
  rw [hOne, hA, hB, hTt] at hsum
  -- x² sum upper bound
  have hxq := MFIrrev.Equilibrium.x_sq_riemann_upper m hδ.le hρ.le P S hS x I hI
    (fun ω => if S.ε 0 ω = i then (1 : ℝ) else 0) h1m (ind_nn i) T hT N hN
  beta_reduce at hxq
  have hBle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLAX) hxq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← hGd] at hBle
  -- tail sum
  have htlr := MFIrrev.Equilibrium.tail_riemann_upper m hδ.le hρ.le P S hS x hx.le I hI
    (fun ω => if S.ε 0 ω = i then (1 : ℝ) else 0) h1m (ind_nn i) hX2' n hn0 T hT N hN
    (by linarith [hN4])
  beta_reduce at htlr
  have hn2 : n / 2 = (r : ℝ) := by rw [hn]; ring
  rw [hn2] at htlr
  have hGr : (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) *
        (if (r : ℝ) < X m S x I t.toNNReal ω then X m S x I t.toNNReal ω ^ 2 else 0))) ∂P) ≠ ⊤ :=
    ne_top_of_lt hr2
  have hTle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGr) htlr
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hTle
  have hGrle := ENNReal.toReal_le_of_le_ofReal (by positivity) hr2.le
  -- final arithmetic
  set Aη := (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      ∑ k ∈ Finset.range N, ENNReal.ofReal ((T : ℝ) / N) * ENNReal.ofReal
        (Real.exp (-m.ρ * ((T : ℝ) * k / N)) * eta m Q (S.ε ((T : ℝ) * k / N).toNNReal ω) *
          X m S x I ((T : ℝ) * k / N).toNNReal ω) ∂P).toReal with hAη
  set Bv := (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      ∑ k ∈ Finset.range N, ENNReal.ofReal ((T : ℝ) / N) * ENNReal.ofReal
        (Real.exp (-m.ρ * ((T : ℝ) * k / N)) * X m S x I ((T : ℝ) * k / N).toNNReal ω ^ 2) ∂P).toReal
    with hBv
  set Tv := (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      ∑ k ∈ Finset.range N, ENNReal.ofReal ((T : ℝ) / N) * ENNReal.ofReal
        (Real.exp (-m.ρ * ((T : ℝ) * k / N)) * (if n < X m S x I ((T : ℝ) * k / N).toNNReal ω then
          X m S x I ((T : ℝ) * k / N).toNNReal ω ^ 2 else 0)) ∂P).toReal with hTv
  set Gr := (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) *
        (if (r : ℝ) < X m S x I t.toNNReal ω then X m S x I t.toNNReal ω ^ 2 else 0))) ∂P).toReal
    with hGrv
  have hB0' : 0 ≤ Bv := ENNReal.toReal_nonneg
  have hT0 : 0 ≤ Tv := ENNReal.toReal_nonneg
  have hGr0 : 0 ≤ Gr := ENNReal.toReal_nonneg
  set CS := ∑ k ∈ Finset.range N, ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
          (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) ∂P with hCS
  set Er := ∑ k ∈ Finset.range N, ∫ ω, (if S.ε 0 ω = i then (1:ℝ) else 0) *
      (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω)) *
          max (X m S x I (T * (k + 1) / N) ω - a (S.ε (T * (k + 1) / N) ω)) 0) ∂P with hEr
  clear_value Aη Bv Tv Gr CS Er
  have hBle' : Bv ≤ (1 + μ) * G := le_trans hBle (mul_le_mul_of_nonneg_right hN3 hG0)
  have hcB : m.c * G - γ ≤ m.c * Bv := by
    have h1 := mul_le_mul_of_nonneg_left hNX hc.le
    have h2 := msd_aux m.c G γ hc
    linarith
  have hμ1 : μ ≤ 1 := by rw [hμ]; exact min_le_right _ _
  have heB : e * T + e * Bv ≤ γ := by
    have h1 : e * (T + 2 * G + 1) = γ := by rw [he]; field_simp
    have h2 : Bv ≤ 2 * G := le_trans hBle' (mul_le_mul_of_nonneg_right (by linarith) hG0)
    have h3 := mul_le_mul_of_nonneg_left h2 he0.le
    have h6 : e * T + e * (2 * G) + e = γ := by rw [← h1]; ring
    linarith
  have hCT : 2 * C * Tv ≤ γ := by
    have hq0 : 0 ≤ γ / (16 * C + 1) := by positivity
    have hexp : Real.exp (m.ρ * ((T : ℝ) / N)) ≤ 2 := by linarith [hN5]
    have h1 : Tv ≤ 4 * 2 * Gr := by
      calc Tv ≤ 4 * Real.exp (m.ρ * ((T : ℝ) / N)) * Gr := hTle
        _ ≤ 4 * 2 * Gr := by gcongr
    have h2 : 2 * C * Tv ≤ 2 * C * (8 * (γ / (16 * C + 1))) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * C)
      have h3 : 2 * C * (4 * 2 * Gr) ≤ 2 * C * (8 * (γ / (16 * C + 1))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      linarith
    have h7 : 2 * C * (8 * (γ / (16 * C + 1))) + γ / (16 * C + 1) = γ := by field_simp; ring
    linarith
  have hκC : m.κ * (Ct - γ / m.κ) ≤ m.κ * CS := mul_le_mul_of_nonneg_left hNC hκ.le
  have hκC' := msd_aux m.κ Ct γ hκ
  have hBE : B * Er ≤ γ := by
    have h1 := mul_le_mul_of_nonneg_left hNE hB0
    have h2 := mdl_aux B γ hB0 hγ0.le
    linarith
  linarith [hv', hsum, hNη, hcB, heB, hCT, hκC, hκC', hBE]

end GE3

section GE4

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma int_init_l [IsProbabilityMeasure P] (hS : IsSetting m P S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I)
    (x : ℝ) (i : Fin 2)
    (hX2 : ∀ s : ℝ≥0, Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      X m S x I s ω ^ 2) P) :
    Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) * (x * (Real.exp (I 0 ω) - 1))) P := by
  have hR := reg_of m P S hS
  have hXm : Measurable (X m S x I 0) := (X_adapt m hS x I hI.1 0).mono (S.ℱ.le 0) le_rfl
  have i1 := int_X1 i _ hXm (hX2 0) hR
  have i2 := ind_integrable hR i (P := P) x
  refine (i1.sub i2).congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.sub_apply, X_zero m hS]; ring

lemma toReal_facts_l (f : Ω → ℝ≥0∞) (hf : Measurable f) (hfin : ∫⁻ ω, f ω ∂P ≠ ⊤)
    (hpt : ∀ ω, f ω ≠ ⊤) :
    Integrable (fun ω => (f ω).toReal) P ∧ ∫ ω, (f ω).toReal ∂P = (∫⁻ ω, f ω ∂P).toReal :=
  ⟨integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfin,
    integral_toReal hf.aemeasurable (Eventually.of_forall fun ω => lt_top_iff_ne_top.2 (hpt ω))⟩

lemma X0_b (hS : IsSetting m P S) {a : Fin 2 → ℝ} (ha : ∀ j, 0 < a j) {x : ℝ} (hx : 0 < x)
    (ω : Ω) (hpos : 0 < barrier m S a x 0 ω) : X m S x (barrier m S a x) 0 ω = a (S.ε 0 ω) := by
  have hR := reg_of m P S hS
  have hb : barrier m S a x 0 ω = gB m S a x 0 ω := by
    rw [barrier_zero_eq m hR a x ω] at hpos ⊢
    rcases le_total (gB m S a x 0 ω) 0 with h | h
    · rw [max_eq_left h] at hpos; exact absurd hpos (lt_irrefl _)
    · exact max_eq_right h
  rw [X_eq, hb, Y_exp_gB m ha hx 0 ω]

lemma init_ge_b (hS : IsSetting m P S) {w : ℝ → Fin 2 → ℝ}
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0)) {a : Fin 2 → ℝ} (ha : ∀ j, 0 < a j)
    (hw_flat : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → deriv (fun z => w z j) y = m.κ)
    {x : ℝ} (hx : 0 < x) (i : Fin 2) (ω : Ω) :
    (if S.ε 0 ω = i then (1 : ℝ) else 0) * w x i +
        m.κ * ((if S.ε 0 ω = i then (1 : ℝ) else 0) * (x * (Real.exp (barrier m S a x 0 ω) - 1))) ≤
      (if S.ε 0 ω = i then (1 : ℝ) else 0) * (Real.exp (-m.ρ * ((0 : ℝ≥0) : ℝ)) *
        w (X m S x (barrier m S a x) 0 ω) (S.ε 0 ω)) := by
  have hX0 := X_zero m hS x (barrier m S a x) ω
  simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul]
  by_cases hi : S.ε 0 ω = i
  · simp only [hi, if_true, one_mul]
    rcases eq_or_lt_of_le (barrier_nonneg' (S := S) m a x 0 ω) with h0 | hpos
    · rw [hX0, ← h0]; simp
    · have hXa := X0_b m hS ha hx ω hpos
      rw [hi] at hXa
      have hge : x ≤ X m S x (barrier m S a x) 0 ω := by
        rw [hX0]; have := Real.one_le_exp (barrier_nonneg' (S := S) m a x 0 ω); nlinarith
      have := w_flat_eq m hw_smooth hw_flat i hx hge hXa.le
      rw [hX0] at this ⊢; nlinarith
  · simp [hi]

theorem vge (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hS : IsSetting m P S) (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (w : ℝ → Fin 2 → ℝ)
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_growth : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (hw_deriv : ∀ j, ∀ y : ℝ, 0 < y → deriv (fun z => w z j) y ≤ m.κ)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (hw_eq : ∀ j, ∀ y : ℝ, 0 < y → a j ≤ y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 = 0)
    (hw_flat : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → deriv (fun z => w z j) y = m.κ)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) (hI : IsAdmissible m P S x i (barrier m S a x)) (T : ℝ≥0) :
    w x i ≤
    ∫ ω, (Real.exp (-m.ρ * T) * w (X m S x (barrier m S a x) T ω) (S.ε T ω)
        + (∫ t in Icc (0 : ℝ) T, Real.exp (-m.ρ * t) *
            (eta m Q (S.ε t.toNNReal ω) * X m S x (barrier m S a x) t.toNNReal ω - m.c * X m S x (barrier m S a x) t.toNNReal ω ^ 2))
        - m.κ * (∫⁻ t in Icc (0 : ℝ) T,
            ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure (barrier m S a x) ω)).toReal)
      ∂(Pcond P S i) := by
  set I := barrier m S a x with hIdef
  have hXa : ∀ t ω, a (S.ε t ω) ≤ X m S x I t ω := fun t ω => Xb_ge m (reg_of m P S hS) ha hx t ω
  have := hS.1
  have hR := reg_of m P S hS
  have hIc := hI.1
  have hη : ∀ j, 0 ≤ eta m Q j := fun j => by
    unfold eta; have := hφ j; have := hζ j; have := Real.rpow_pos_of_pos (hQ j) (-m.α); positivity
  have h1m' : Measurable fun ω => if S.ε 0 ω = i then (1 : ℝ) else 0 :=
    (ind_meas hR i).mono (S.ℱ.le 0) le_rfl
  have hXm : ∀ t, Measurable (X m S x I t) := fun t =>
    (X_adapt m hS x I hIc.1 t).mono (S.ℱ.le t) le_rfl
  have hεm : ∀ t, Measurable (S.ε t) := fun t => (hR.adapt t).mono (S.ℱ.le t) le_rfl
  have hX2' := adm_x2 m hS hδ.le hρ.le x i I hI
  have hX2 : ∀ s : ℝ≥0, Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      X m S x I s ω ^ 2) P := fun s =>
    (lintegral_ofReal_ne_top_iff_integrable (h1m'.mul ((hXm s).pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun ω => mul_nonneg (ind_nn i ω) (sq_nonneg _))).1 (hX2' s)
  obtain ⟨K, hK, hwK⟩ := hw_growth
  have hwc : ∀ j, ContinuousOn (fun y => w y j) (Ici 0) := fun j => (hw_smooth j).continuousOn
  have hPB : 0 < (P (S.ε 0 ⁻¹' {i})).toReal :=
    ENNReal.toReal_pos (hS.2.2.2.2.1 i).ne' (measure_ne_top _ _)
  rw [int_cond m hS i]
  suffices hmain : ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (Real.exp (-m.ρ * T) * w (X m S x I T ω) (S.ε T ω)
        + (∫ t in Icc (0 : ℝ) T, Real.exp (-m.ρ * t) *
            (eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω - m.c * X m S x I t.toNNReal ω ^ 2))
        - m.κ * (∫⁻ t in Icc (0 : ℝ) T,
            ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω)).toReal) ∂P
      ≥ (P (S.ε 0 ⁻¹' {i})).toReal * w x i by
    calc w x i = ((P (S.ε 0 ⁻¹' {i})).toReal)⁻¹ * ((P (S.ε 0 ⁻¹' {i})).toReal * w x i) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hmain (inv_nonneg.2 hPB.le)
  have iF1 := int_w i w hwc K hK hwK _ (hXm T) (fun ω => by unfold X; positivity) _ (hεm T)
    (Real.exp (-m.ρ * T)) (hX2 T) hR
  have iJ := int_init_l m hS hIc x i hX2
  have iC := ind_integrable hR i (P := P) (w x i)
  by_cases hT0 : T = 0
  · subst hT0
    have e0 : ∀ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (Real.exp (-m.ρ * ((0 : ℝ≥0) : ℝ)) * w (X m S x I 0 ω) (S.ε 0 ω)
        + (∫ t in Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ), Real.exp (-m.ρ * t) *
            (eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω - m.c * X m S x I t.toNNReal ω ^ 2))
        - m.κ * (∫⁻ t in Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ),
            ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω)).toReal) =
        (if S.ε 0 ω = i then (1 : ℝ) else 0) * (Real.exp (-m.ρ * ((0 : ℝ≥0) : ℝ)) *
          w (X m S x I 0 ω) (S.ε 0 ω))
        - m.κ * ((if S.ε 0 ω = i then (1 : ℝ) else 0) * (x * (Real.exp (I 0 ω) - 1))) := by
      intro ω
      have h3 := (F3_path m hS hIc x hx.le hρ.le ω 0 le_rfl).1
      rw [Ioc_self, Measure.restrict_empty, lintegral_zero_measure, add_zero] at h3
      simp only [NNReal.coe_zero]
      rw [h3, ENNReal.toReal_ofReal (by
        have := Real.one_le_exp (hI.1.2.1 0 ω); nlinarith), Icc_self,
        Measure.restrict_eq_zero.2 (Real.volume_singleton), integral_zero_measure]
      ring
    rw [integral_congr_ae (Eventually.of_forall e0), integral_sub iF1 (iJ.const_mul _),
      integral_const_mul]
    have h1 : ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * w x i ∂P +
          m.κ * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * (x * (Real.exp (I 0 ω) - 1)) ∂P ≤
        ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * (Real.exp (-m.ρ * ((0 : ℝ≥0) : ℝ)) *
        w (X m S x I 0 ω) (S.ε 0 ω)) ∂P := by
      rw [← integral_const_mul, ← integral_add iC (iJ.const_mul _)]
      refine integral_mono (iC.add (iJ.const_mul _)) iF1 fun ω => ?_
      have := init_ge_b m hS hw_smooth ha hw_flat hx i ω
      simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul] at this ⊢
      exact this
    rw [integral_mul_const, ind_int_eq' hR i] at h1
    linarith
  · have hT : 0 < (T : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hT0)
    obtain ⟨hGI, hCI⟩ := adm_parts m hS x i I hI
    have hLAX : ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) *
          X m S x I t.toNNReal ω ^ 2)) ∂P ≠ ⊤ :=
      ne_top_of_le_ne_top hGI (lintegral_mono fun ω =>
        mul_le_mul_of_nonneg_left (lintegral_mono_set Ico_subset_Ici_self) zero_le)
    have hLC : ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) * ∫⁻ t in Ioc (0 : ℝ) T,
        ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω) ∂P ≠ ⊤ :=
      ne_top_of_le_ne_top hCI (lintegral_mono fun ω =>
        mul_le_mul_of_nonneg_left (lintegral_mono_set (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self))
          zero_le)
    set E := |eta m Q 0| + |eta m Q 1| with hE
    have hLAη : ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) * eta m Q (S.ε t.toNNReal ω) *
          X m S x I t.toNNReal ω)) ∂P ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ ω, ENNReal.ofReal E * (ENNReal.ofReal T +
          ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) * (∫⁻ t in Ico 0 (T : ℝ),
            ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2))) ∂P) ?_
        (lintegral_mono fun ω => ?_)
      · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
          lintegral_const]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
          ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _), hLAX⟩)
      · by_cases hi : S.ε 0 ω = i
        · simp only [hi, if_true, ENNReal.ofReal_one, one_mul]
          calc (∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) * eta m Q (S.ε t.toNNReal ω) *
                X m S x I t.toNNReal ω))
              ≤ ∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal E * (1 + ENNReal.ofReal (Real.exp (-m.ρ * t) *
                X m S x I t.toNNReal ω ^ 2)) := by
                refine setLIntegral_mono' measurableSet_Ico fun t ht => ?_
                rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
                  ← ENNReal.ofReal_mul (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                have hb := epsG_bdd (eta m Q) (S.ε t.toNNReal ω)
                have hX0 : 0 ≤ X m S x I t.toNNReal ω := by unfold X; positivity
                have he1 : Real.exp (-m.ρ * t) ≤ 1 := by
                  rw [Real.exp_le_one_iff]; nlinarith [ht.1]
                have he0 := Real.exp_pos (-m.ρ * t)
                have hηj := hη (S.ε t.toNNReal ω)
                have hE0 : 0 ≤ E := by positivity
                have h1 : eta m Q (S.ε t.toNNReal ω) ≤ E := le_trans (le_abs_self _) hb
                have h2 : X m S x I t.toNNReal ω ≤ 1 + X m S x I t.toNNReal ω ^ 2 := by
                  nlinarith [sq_nonneg (X m S x I t.toNNReal ω - 1)]
                calc Real.exp (-m.ρ * t) * eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω
                    ≤ Real.exp (-m.ρ * t) * E * (1 + X m S x I t.toNNReal ω ^ 2) := by gcongr
                  _ ≤ E * (1 + Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2) := by nlinarith
            _ = ENNReal.ofReal E * (ENNReal.ofReal T + ∫⁻ t in Ico 0 (T : ℝ),
                ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)) := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const]
                simp [Real.volume_Ico]
        · simp [hi]
    have heta := eta_conv_b m hS hδ.le hρ.le ha hx (eta m Q) _ h1m' (ind_nn i) (ind_le i) T hT
    have herr := MFIrrev.Equilibrium.barrier_err_tendsto m hδ hρ P S hS a ha x hx i T
    have key := vge_key m hδ hσ hp hρ hc hκ hS Q hη w hw_smooth ⟨K, hK, hwK⟩ hw_deriv a ha hw_eq hw_flat
      x hx i I hIc hXa hX2' T hT (err0_b m hS ha hx) herr heta hLAη hLAX hLC
    -- measurability of the path functionals
    have hXj := X_jmeas m hR hIc x
    have hAηm : Measurable fun ω => ∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) *
        eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω) := by
      have hG : Measurable (fun p : ℝ × Ω => ENNReal.ofReal (Real.exp (-m.ρ * p.1) *
          eta m Q (S.ε p.1.toNNReal p.2) * X m S x I p.1.toNNReal p.2)) :=
        (((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
          (epsG_meas S hR.adapt hR.rc (eta m Q))).mul hXj).ennreal_ofReal
      exact hG.lintegral_prod_left'
    have hAXm : Measurable fun ω => ∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) *
        X m S x I t.toNNReal ω ^ 2) := by
      have hG : Measurable (fun p : ℝ × Ω => ENNReal.ofReal (Real.exp (-m.ρ * p.1) *
          X m S x I p.1.toNNReal p.2 ^ 2)) :=
        ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
          (hXj.pow_const 2)).ennreal_ofReal
      exact hG.lintegral_prod_left'
    have hACm := Ioc_meas m hS hIc x T
    have h1e := h1m'.ennreal_ofReal
    have hACfin : ∀ ω, ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        Y m S x t.toNNReal ω) ∂(expMeasure I ω) ≠ ⊤ := fun ω => by
      have h3 := F3_path m hS hIc x hx.le hρ.le ω T T.2
      intro htop; rw [htop, add_top] at h3; exact h3.2 h3.1
    have hind1 : ∀ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) ≤ 1 := fun ω => by
      rw [ENNReal.ofReal_le_one]; exact ind_le i ω
    obtain ⟨iη, Iη⟩ := toReal_facts_l (P := P) (fun ω => ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      ∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) * eta m Q (S.ε t.toNNReal ω) *
        X m S x I t.toNNReal ω)) (h1e.mul hAηm) hLAη (fun ω => ne_top_of_le_ne_top
          (F2_path m hR hρ.le hIc x hx.le Q hη ω T).2.1 (mul_le_of_le_one_left zero_le (hind1 ω)))
    obtain ⟨iX, IX⟩ := toReal_facts_l (P := P) (fun ω => ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      ∫⁻ t in Ico 0 (T : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2))
        (h1e.mul hAXm) hLAX (fun ω => ne_top_of_le_ne_top
          (F2_path m hR hρ.le hIc x hx.le Q hη ω T).2.2 (mul_le_of_le_one_left zero_le (hind1 ω)))
    obtain ⟨iCt, IC⟩ := toReal_facts_l (P := P) (fun ω => ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω)
        ∂(expMeasure I ω)) (h1e.mul hACm) hLC (fun ω => ne_top_of_le_ne_top
          (hACfin ω) (mul_le_of_le_one_left zero_le (hind1 ω)))
    have hdec : ∀ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (Real.exp (-m.ρ * T) * w (X m S x I T ω) (S.ε T ω)
        + (∫ t in Icc (0 : ℝ) T, Real.exp (-m.ρ * t) *
            (eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω - m.c * X m S x I t.toNNReal ω ^ 2))
        - m.κ * (∫⁻ t in Icc (0 : ℝ) T,
            ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω)).toReal) =
      (if S.ε 0 ω = i then (1 : ℝ) else 0) * (Real.exp (-m.ρ * T) * w (X m S x I T ω) (S.ε T ω))
      + (ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) * ∫⁻ t in Ico 0 (T : ℝ),
          ENNReal.ofReal (Real.exp (-m.ρ * t) * eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω)).toReal
      - m.c * (ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) * ∫⁻ t in Ico 0 (T : ℝ),
          ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)).toReal
      - m.κ * ((if S.ε 0 ω = i then (1 : ℝ) else 0) * (x * (Real.exp (I 0 ω) - 1))
        + (ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) * ∫⁻ t in Ioc (0 : ℝ) T,
          ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω)).toReal) := by
      intro ω
      have h2 := (F2_path m hR hρ.le hIc x hx.le Q hη ω T).1
      have h3 := (F3_path m hS hIc x hx.le hρ.le ω T T.2).1
      have hJ0 : 0 ≤ x * (Real.exp (I 0 ω) - 1) := by
        have := Real.one_le_exp (hI.1.2.1 0 ω); nlinarith
      rw [h2, h3, ENNReal.toReal_add ENNReal.ofReal_ne_top (hACfin ω), ENNReal.toReal_ofReal hJ0]
      by_cases hi : S.ε 0 ω = i
      · simp only [hi, if_true, ENNReal.ofReal_one, one_mul]; try ring
      · simp only [hi, if_false, ENNReal.ofReal_zero, zero_mul, ENNReal.toReal_zero]; ring
    rw [integral_congr_ae (Eventually.of_forall hdec)]
    rw [integral_sub (Integrable.sub' (iF1.fun_add iη) (iX.const_mul m.c)) ((iJ.fun_add iCt).const_mul m.κ),
      integral_sub (iF1.fun_add iη) (iX.const_mul m.c), integral_add iF1 iη, integral_const_mul,
      integral_const_mul, integral_add iJ iCt, Iη, IX, IC]
    linarith [key]

end GE4

end MFIrrevOS

open MFIrrevOS MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω)
    (hS : IsSetting m P S) (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (w : ℝ → Fin 2 → ℝ)
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_growth : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (hw_deriv : ∀ j, ∀ y : ℝ, 0 < y → deriv (fun z => w z j) y ≤ m.κ)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (hw_eq : ∀ j, ∀ y : ℝ, 0 < y → a j ≤ y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 = 0)
    (hw_flat : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → deriv (fun z => w z j) y = m.κ)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) (hI : IsAdmissible m P S x i (barrier m S a x)) (T : ℝ≥0) :
    w x i ≤
    ∫ ω, (Real.exp (-m.ρ * T) * w (X m S x (barrier m S a x) T ω) (S.ε T ω)
        + (∫ t in Icc (0 : ℝ) T, Real.exp (-m.ρ * t) *
            (eta m Q (S.ε t.toNNReal ω) * X m S x (barrier m S a x) t.toNNReal ω - m.c * X m S x (barrier m S a x) t.toNNReal ω ^ 2))
        - m.κ * (∫⁻ t in Icc (0 : ℝ) T,
            ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure (barrier m S a x) ω)).toReal)
      ∂(Pcond P S i) :=
  vge m hδ hσ hp hρ hc hκ hφ hζ (P := P) hS Q hQ w hw_smooth hw_growth hw_deriv a ha hw_eq hw_flat
    x hx i hI T
