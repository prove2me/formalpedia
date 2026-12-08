-- Prove2me | solution 1 for MFIrrev.Equilibrium.stopPayoff_dyadic_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T21:16:48.021781+00:00
-- url     : https://prove2.me/submissions/25124a8c-2df0-402f-87eb-0b4e0356ab0b

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_e4.hex_05.Thm_MFIrrev_Equilibrium_ito_exponential_le_one

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevDA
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

lemma Xbar_mean (hS : IsSetting m P S) (x : ℝ) (hx : 0 ≤ x) (i : Fin 2) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Xbar m S x t ω) ∂(Pcond P S i)
      ≤ ENNReal.ofReal (x * Real.exp ((smax m - m.δ) * t)) := by
  have hR := reg_of m P S hS
  have hpt : ∀ ω, ENNReal.ofReal (Xbar m S x t ω)
      ≤ ENNReal.ofReal (x * Real.exp ((smax m - m.δ) * t))
        * ENNReal.ofReal (Real.exp (S.M t ω - sigSqInt m S t ω / 2)) := by
    intro ω
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Xbar_split]
    have h1 : Real.exp (-(m.δ * t) + sigSqInt m S t ω) ≤ Real.exp ((smax m - m.δ) * t) := by
      apply Real.exp_le_exp.2
      have := sigSqInt_le m hR t ω
      nlinarith
    have h2 := Real.exp_pos (S.M t ω - sigSqInt m S t ω / 2)
    calc x * Real.exp (S.M t ω - sigSqInt m S t ω / 2) * Real.exp (-(m.δ * t) + sigSqInt m S t ω)
        ≤ x * Real.exp (S.M t ω - sigSqInt m S t ω / 2) * Real.exp ((smax m - m.δ) * t) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  calc ∫⁻ ω, ENNReal.ofReal (Xbar m S x t ω) ∂(Pcond P S i)
      ≤ ∫⁻ ω, ENNReal.ofReal (x * Real.exp ((smax m - m.δ) * t))
        * ENNReal.ofReal (Real.exp (S.M t ω - sigSqInt m S t ω / 2)) ∂(Pcond P S i) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (x * Real.exp ((smax m - m.δ) * t))
        * ∫⁻ ω, ENNReal.ofReal (Real.exp (S.M t ω - sigSqInt m S t ω / 2)) ∂(Pcond P S i) := by
        rw [lintegral_const_mul]
        have := sigSqInt_meas m hR t
        have := hR.Mmeas t
        fun_prop
    _ ≤ ENNReal.ofReal (x * Real.exp ((smax m - m.δ) * t)) * 1 := by
        gcongr
        exact ito_exponential_le_one m P S hS i t
    _ = _ := mul_one _


/-- discounted capacity `e^{-(ρ+δ)t} X̄_t` -/
noncomputable def gD (x : ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(m.ρ + m.δ) * t) * Xbar m S x t.toNNReal ω

lemma gD_meas (hR : Reg S) (x : ℝ) : Measurable fun p : Ω × ℝ => gD m (S := S) x p.2 p.1 := by
  unfold gD
  have h := (Xbar_meas m hR x).comp
    ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  exact (Real.measurable_exp.comp (measurable_const.mul measurable_snd)).mul h

lemma gD_nonneg (x : ℝ) (hx : 0 ≤ x) (t : ℝ) (ω : Ω) : 0 ≤ gD m (S := S) x t ω := by
  unfold gD Xbar; positivity

noncomputable def Zl (x : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (gD m (S := S) x t ω)

lemma Zl_meas (hR : Reg S) (x : ℝ) : Measurable (Zl m (S := S) x) := by
  unfold Zl
  exact ((gD_meas m hR x).ennreal_ofReal).lintegral_prod_right'

lemma Zl_mean (hS : IsSetting m P S) (hρ : 0 < m.ρ) (hδ : 0 < m.δ)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (x : ℝ) (hx : 0 ≤ x) (i : Fin 2) :
    ∫⁻ ω, Zl m (S := S) x ω ∂(Pcond P S i)
      ≤ ENNReal.ofReal (x / (m.ρ + 2 * m.δ - smax m)) := by
  have hR := reg_of m P S hS
  haveI := pcond_prob m hS i
  have hr : 0 < m.ρ + 2 * m.δ - smax m := by
    have : 0 ≤ smax m := le_max_of_le_left (sq_nonneg _)
    unfold smax at *; linarith
  unfold Zl
  rw [lintegral_lintegral_swap ((gD_meas m hR x).ennreal_ofReal.aemeasurable)]
  calc ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal (gD m (S := S) x t ω) ∂(Pcond P S i)
      ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-(m.ρ + 2 * m.δ - smax m) * t)) := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro t ht
        have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
        unfold gD
        simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        have hXm : Measurable fun ω => ENNReal.ofReal (Xbar m S x t.toNNReal ω) :=
          ((Xbar_meas m hR x).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
        rw [lintegral_const_mul _ hXm]
        have hm := Xbar_mean m hS x hx i t.toNNReal
        calc ENNReal.ofReal (Real.exp (-(m.ρ + m.δ) * t))
              * ∫⁻ ω, ENNReal.ofReal (Xbar m S x t.toNNReal ω) ∂(Pcond P S i)
            ≤ ENNReal.ofReal (Real.exp (-(m.ρ + m.δ) * t))
              * ENNReal.ofReal (x * Real.exp ((smax m - m.δ) * t.toNNReal)) := by gcongr
          _ = _ := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.coe_toNNReal _ ht0]
            congr 1
            rw [mul_left_comm, ← Real.exp_add]
            congr 2; ring
    _ = ENNReal.ofReal (x / (m.ρ + 2 * m.δ - smax m)) := by
        have hint : IntegrableOn (fun t : ℝ => x * Real.exp (-(m.ρ + 2 * m.δ - smax m) * t))
            (Ioi 0) := (exp_neg_integrableOn_Ioi 0 hr).const_mul x
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun t => by positivity)]
        congr 1
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
        simp only [mul_zero, Real.exp_zero]
        field_simp


lemma eta_pos (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j) (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (j : Fin 2) : 0 < eta m Q j := by
  unfold eta
  have := Real.rpow_pos_of_pos (hQ j) (-m.α)
  have := hφ j; have := hζ j
  positivity

lemma payoff_ge (hR : Reg S) (hρδ : 0 < m.ρ + m.δ) (hc : 0 < m.c) (hκ : 0 < m.κ)
    (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j) (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (x : ℝ) (hx : 0 ≤ x) (τ : Ω → WithTop ℝ≥0) (ω : Ω) (hZ : Zl m (S := S) x ω < ⊤) :
    -(2 * m.c) * (Zl m (S := S) x ω).toReal ≤ stopPayoff m S Q x τ ω := by
  set hE : ℝ → ℝ := fun t => Real.exp (-(m.ρ + m.δ) * t) * eta m Q (S.ε t.toNNReal ω) with hhE
  have hgc : Continuous fun t => gD m (S := S) x t ω := by
    unfold gD
    have := (Xbar_cont m hR x ω).comp continuous_real_toNNReal
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul this
  have hg0 : ∀ t, 0 ≤ gD m (S := S) x t ω := fun t => gD_nonneg m x hx t ω
  have hgi : IntegrableOn (fun t => gD m (S := S) x t ω) (Ioi 0) := by
    refine ⟨hgc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)]
    exact hZ
  have hZr : (Zl m (S := S) x ω).toReal = ∫ t in Ioi (0 : ℝ), gD m (S := S) x t ω := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0) hgc.aestronglyMeasurable]
    rfl
  have hE0 : ∀ t, 0 ≤ hE t := fun t => by
    have := eta_pos m hφ hζ Q hQ (S.ε t.toNNReal ω)
    simp only [hhE]; positivity
  have hEi : IntegrableOn hE (Ioi 0) := by
    have hmeas : Measurable hE :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
        (epsG_path hR (eta m Q) ω)
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hρδ).const_mul
      (|eta m Q 0| + |eta m Q 1|)) hmeas.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (epsG_bdd (eta m Q) _) (Real.exp_pos _).le
  have hrc : (fun t => runCost m S Q x t ω) = fun t => hE t - 2 * m.c * gD m (S := S) x t ω := by
    funext t; simp only [hhE, runCost, gD]; ring
  unfold stopPayoff
  cases hτ : τ ω using WithTop.recTopCoe with
  | top =>
    simp only
    rw [hrc, integral_sub hEi (hgi.const_mul _), integral_const_mul, hZr]
    have : 0 ≤ ∫ t in Ioi (0 : ℝ), hE t :=
      setIntegral_nonneg (μ := volume) measurableSet_Ioi fun t _ => hE0 t
    linarith
  | coe s =>
    simp only
    have hs : (0 : ℝ) ≤ s := s.2
    have hsub : Ioc (0 : ℝ) s ⊆ Ioi 0 := Ioc_subset_Ioi_self
    have hEs : IntervalIntegrable hE volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hEi.mono_set hsub)
    have hgs : IntervalIntegrable (fun t => gD m (S := S) x t ω) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hgi.mono_set hsub)
    rw [hrc, intervalIntegral.integral_sub hEs (hgs.const_mul _),
      intervalIntegral.integral_const_mul, hZr]
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..s, hE t := intervalIntegral.integral_nonneg hs fun t _ => hE0 t
    have h2 : ∫ t in (0 : ℝ)..s, gD m (S := S) x t ω ≤ ∫ t in Ioi (0 : ℝ), gD m (S := S) x t ω := by
      rw [intervalIntegral.integral_of_le hs]
      exact setIntegral_mono_set hgi (Eventually.of_forall hg0) hsub.eventuallyLE
    have h3 : 0 ≤ m.κ * Real.exp (-(m.ρ + m.δ) * (s : ℝ)) := by positivity
    nlinarith


lemma payoff_int_ge (hS : IsSetting m P S) (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (x : ℝ) (hx : 0 ≤ x) (i : Fin 2)
    (τ : Ω → WithTop ℝ≥0) :
    -(2 * m.c * (x / (m.ρ + 2 * m.δ - smax m))) ≤ ∫ ω, stopPayoff m S Q x τ ω ∂(Pcond P S i) := by
  have hR := reg_of m P S hS
  have hr : 0 < m.ρ + 2 * m.δ - smax m := by
    have : 0 ≤ smax m := le_max_of_le_left (sq_nonneg _)
    unfold smax at *; linarith
  have hB : 0 ≤ x / (m.ρ + 2 * m.δ - smax m) := div_nonneg hx hr.le
  by_cases hint : Integrable (fun ω => stopPayoff m S Q x τ ω) (Pcond P S i)
  · have hZm := Zl_meas m hR x
    have hZ := Zl_mean m hS hρ hδ hA21 x hx i
    have hZne : ∫⁻ ω, Zl m (S := S) x ω ∂(Pcond P S i) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ
    have hlt := ae_lt_top hZm hZne
    have hZi := integrable_toReal_of_lintegral_ne_top hZm.aemeasurable hZne
    have h1 : ∫ ω, -(2 * m.c) * (Zl m (S := S) x ω).toReal ∂(Pcond P S i)
        ≤ ∫ ω, stopPayoff m S Q x τ ω ∂(Pcond P S i) := by
      apply integral_mono_ae (hZi.const_mul _) hint
      filter_upwards [hlt] with ω hω
      exact payoff_ge m hR (by linarith) hc hκ hφ hζ Q hQ x hx τ ω hω
    rw [integral_const_mul, integral_toReal hZm.aemeasurable hlt] at h1
    have h2 : (∫⁻ ω, Zl m (S := S) x ω ∂(Pcond P S i)).toReal
        ≤ x / (m.ρ + 2 * m.δ - smax m) := ENNReal.toReal_le_of_le_ofReal hB hZ
    nlinarith
  · rw [integral_undef hint]
    have : 0 ≤ 2 * m.c * (x / (m.ρ + 2 * m.δ - smax m)) := by positivity
    linarith

end Growth

section Anti
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

/-- discounted revenue part of the running cost -/
noncomputable def hEf (Q : Fin 2 → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(m.ρ + m.δ) * t) * eta m Q (S.ε t.toNNReal ω)

/-- the constant `∫_0^∞ (|η_1|+|η_2|) e^{-(ρ+δ)t} dt` -/
noncomputable def C0 (Q : Fin 2 → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (|eta m Q 0| + |eta m Q 1|) * Real.exp (-(m.ρ + m.δ) * t)

lemma C0_nonneg (Q : Fin 2 → ℝ) : 0 ≤ C0 m Q :=
  setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity

lemma runCost_eq (Q : Fin 2 → ℝ) (x : ℝ) (ω : Ω) :
    (fun t => runCost m S Q x t ω) =
      fun t => hEf m (S := S) Q t ω - 2 * m.c * gD m (S := S) x t ω := by
  funext t; simp only [hEf, runCost, gD]; ring

lemma runCost_meas (hR : Reg S) (Q : Fin 2 → ℝ) (x : ℝ) :
    Measurable fun p : ℝ × Ω => runCost m S Q x p.1 p.2 := by
  unfold runCost
  have h1 := epsG_meas S hR.adapt hR.rc (eta m Q)
  have h2 := (Xbar_meas m hR x).comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have h3 : Measurable fun p : ℝ × Ω => Real.exp (-(m.ρ + m.δ) * p.1) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_fst)
  exact h3.mul (h1.sub (measurable_const.mul h2))

lemma runCost_ii (hR : Reg S) (Q : Fin 2 → ℝ) (x : ℝ) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun t => runCost m S Q x t ω) volume a b := by
  have he : Continuous fun t : ℝ => Real.exp (-(m.ρ + m.δ) * t) := by fun_prop
  have hX : Continuous fun t : ℝ => Xbar m S x t.toNNReal ω :=
    (Xbar_cont m hR x ω).comp continuous_real_toNNReal
  have hη : IntervalIntegrable (fun t : ℝ => eta m Q (S.ε t.toNNReal ω)) volume a b :=
    intervalIntegrable_of_bdd (epsG_path hR (eta m Q) ω) _ (fun t => epsG_bdd (eta m Q) _) a b
  have : (fun t => runCost m S Q x t ω) = fun t => Real.exp (-(m.ρ + m.δ) * t) *
      eta m Q (S.ε t.toNNReal ω) - Real.exp (-(m.ρ + m.δ) * t) *
      (2 * m.c * Xbar m S x t.toNNReal ω) := by
    funext t; unfold runCost; ring
  rw [this]
  exact (hη.continuousOn_mul he.continuousOn).sub
    ((he.mul (continuous_const.mul hX)).intervalIntegrable a b)

/-- payoff of stopping at the deterministic time `s` -/
noncomputable def Gs (Q : Fin 2 → ℝ) (x : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ t in (0 : ℝ)..(s : ℝ), runCost m S Q x t ω) + m.κ * Real.exp (-(m.ρ + m.δ) * (s : ℝ))

lemma payoff_meas (hR : Reg S) (Q : Fin 2 → ℝ) (x : ℝ) (τ : Ω → WithTop ℝ≥0)
    (hτ : IsStoppingTime S.ℱ τ) : Measurable (stopPayoff m S Q x τ) := by
  have hsm : StronglyMeasurable (Function.uncurry fun (ω : Ω) (t : ℝ) => runCost m S Q x t ω) :=
    ((runCost_meas m hR Q x).comp measurable_swap).stronglyMeasurable
  have hGm : ∀ s, Measurable (Gs m (S := S) Q x s) := by
    intro s
    have : Gs m (S := S) Q x s = fun ω => (∫ t in Ioc (0 : ℝ) s, runCost m S Q x t ω) +
        m.κ * Real.exp (-(m.ρ + m.δ) * (s : ℝ)) := by
      funext ω; unfold Gs; rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg s)]
    rw [this]
    exact (hsm.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) s))).measurable.add
      measurable_const
  have hGc : ∀ ω, Continuous fun s => Gs m (S := S) Q x s ω := by
    intro ω
    have := intervalIntegral.continuous_primitive (fun a b => runCost_ii m hR Q x ω a b) 0
    unfold Gs
    exact (this.comp NNReal.continuous_coe).add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)))
  have hGj : Measurable (Function.uncurry (Gs m (S := S) Q x)) :=
    measurable_uncurry_of_continuous_of_measurable hGc hGm
  have hI : Measurable fun ω => ∫ t in Ioi (0 : ℝ), runCost m S Q x t ω :=
    (hsm.integral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
  have he : stopPayoff m S Q x τ = fun ω => if τ ω = ⊤ then ∫ t in Ioi (0 : ℝ), runCost m S Q x t ω
      else Gs m (S := S) Q x ((τ ω).untopD 0) ω := by
    funext ω; unfold stopPayoff
    cases h : τ ω using WithTop.recTopCoe with
    | top => simp
    | coe a => simp only [WithTop.coe_ne_top, if_false, WithTop.untopD_coe]; rfl
  rw [he]
  exact Measurable.ite hτ.measurableSet_eq_top hI
    (hGj.comp ((hτ.measurable'.untopD 0).prodMk measurable_id))

lemma gD_cont (hR : Reg S) (x : ℝ) (ω : Ω) : Continuous fun t => gD m (S := S) x t ω := by
  unfold gD
  have := (Xbar_cont m hR x ω).comp continuous_real_toNNReal
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul this

lemma gD_int (hR : Reg S) (x : ℝ) (hx : 0 ≤ x) (ω : Ω) (hZ : Zl m (S := S) x ω < ⊤) :
    IntegrableOn (fun t => gD m (S := S) x t ω) (Ioi 0) := by
  refine ⟨(gD_cont m hR x ω).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => gD_nonneg m x hx t ω)]
  exact hZ

lemma hEf_int (hR : Reg S) (hρδ : 0 < m.ρ + m.δ) (Q : Fin 2 → ℝ) (ω : Ω) :
    IntegrableOn (fun t => hEf m (S := S) Q t ω) (Ioi 0) := by
  have hmeas : Measurable fun t => hEf m (S := S) Q t ω :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      (epsG_path hR (eta m Q) ω)
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hρδ).const_mul
    (|eta m Q 0| + |eta m Q 1|)) hmeas.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  unfold hEf
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (epsG_bdd (eta m Q) _) (Real.exp_pos _).le

lemma hEf_le_C0 (hR : Reg S) (hρδ : 0 < m.ρ + m.δ) (Q : Fin 2 → ℝ) (ω : Ω) :
    ∫ t in Ioi (0 : ℝ), hEf m (S := S) Q t ω ≤ C0 m Q := by
  unfold C0
  refine integral_mono (hEf_int m hR hρδ Q ω)
    ((exp_neg_integrableOn_Ioi 0 hρδ).const_mul (|eta m Q 0| + |eta m Q 1|)) fun t => ?_
  unfold hEf
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (epsG_bdd (eta m Q) _))
    (Real.exp_pos _).le

lemma payoff_le (hR : Reg S) (hρδ : 0 < m.ρ + m.δ) (hc : 0 < m.c) (hκ : 0 < m.κ)
    (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j) (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (x : ℝ) (hx : 0 ≤ x) (τ : Ω → WithTop ℝ≥0) (ω : Ω) (hZ : Zl m (S := S) x ω < ⊤) :
    stopPayoff m S Q x τ ω ≤ C0 m Q + m.κ := by
  have hEi := hEf_int m hR hρδ Q ω
  have hgi := gD_int m hR x hx ω hZ
  have hE0 : ∀ t, 0 ≤ hEf m (S := S) Q t ω := fun t => by
    have := eta_pos m hφ hζ Q hQ (S.ε t.toNNReal ω)
    unfold hEf; positivity
  have hg0 : ∀ t, 0 ≤ gD m (S := S) x t ω := fun t => gD_nonneg m x hx t ω
  have hC := hEf_le_C0 m hR hρδ Q ω
  unfold stopPayoff
  cases hτ : τ ω using WithTop.recTopCoe with
  | top =>
    simp only
    rw [runCost_eq, integral_sub hEi (hgi.const_mul _), integral_const_mul]
    have : 0 ≤ ∫ t in Ioi (0 : ℝ), gD m (S := S) x t ω :=
      setIntegral_nonneg measurableSet_Ioi fun t _ => hg0 t
    nlinarith
  | coe s =>
    simp only
    have hs : (0 : ℝ) ≤ s := s.2
    have hsub : Ioc (0 : ℝ) s ⊆ Ioi 0 := Ioc_subset_Ioi_self
    have hEs : IntervalIntegrable (fun t => hEf m (S := S) Q t ω) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hEi.mono_set hsub)
    have hgs : IntervalIntegrable (fun t => gD m (S := S) x t ω) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hgi.mono_set hsub)
    rw [runCost_eq, intervalIntegral.integral_sub hEs (hgs.const_mul _),
      intervalIntegral.integral_const_mul]
    have h1 : ∫ t in (0 : ℝ)..s, hEf m (S := S) Q t ω ≤ ∫ t in Ioi (0 : ℝ), hEf m (S := S) Q t ω := by
      rw [intervalIntegral.integral_of_le hs]
      exact setIntegral_mono_set hEi (Eventually.of_forall hE0) hsub.eventuallyLE
    have h2 : 0 ≤ ∫ t in (0 : ℝ)..s, gD m (S := S) x t ω :=
      intervalIntegral.integral_nonneg hs fun t _ => hg0 t
    have h3 : Real.exp (-(m.ρ + m.δ) * (s : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith

lemma payoff_mono (hR : Reg S) (hρδ : 0 < m.ρ + m.δ) (hc : 0 < m.c)
    (Q : Fin 2 → ℝ) (x x' : ℝ) (hx : 0 ≤ x) (hxx : x ≤ x') (τ : Ω → WithTop ℝ≥0) (ω : Ω)
    (hZ : Zl m (S := S) x ω < ⊤) (hZ' : Zl m (S := S) x' ω < ⊤) :
    stopPayoff m S Q x' τ ω ≤ stopPayoff m S Q x τ ω := by
  have hEi := hEf_int m hR hρδ Q ω
  have hgi := gD_int m hR x hx ω hZ
  have hgi' := gD_int m hR x' (hx.trans hxx) ω hZ'
  have hle : ∀ t, gD m (S := S) x t ω ≤ gD m (S := S) x' t ω := fun t => by
    unfold gD Xbar
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxx (Real.exp_pos _).le)
      (Real.exp_pos _).le
  unfold stopPayoff
  cases hτ : τ ω using WithTop.recTopCoe with
  | top =>
    simp only
    rw [runCost_eq m Q x', runCost_eq m Q x, integral_sub hEi (hgi'.const_mul _),
      integral_sub hEi (hgi.const_mul _), integral_const_mul, integral_const_mul]
    have := integral_mono hgi hgi' hle
    nlinarith
  | coe s =>
    simp only
    have hs : (0 : ℝ) ≤ s := s.2
    have hsub : Ioc (0 : ℝ) s ⊆ Ioi 0 := Ioc_subset_Ioi_self
    have hEs : IntervalIntegrable (fun t => hEf m (S := S) Q t ω) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hEi.mono_set hsub)
    have hgs : IntervalIntegrable (fun t => gD m (S := S) x t ω) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hgi.mono_set hsub)
    have hgs' : IntervalIntegrable (fun t => gD m (S := S) x' t ω) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hgi'.mono_set hsub)
    rw [runCost_eq m Q x', runCost_eq m Q x, intervalIntegral.integral_sub hEs (hgs'.const_mul _),
      intervalIntegral.integral_sub hEs (hgs.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_mono_on hs hgs hgs' fun t _ => hle t
    nlinarith

lemma Zl_ae (hS : IsSetting m P S) (hρ : 0 < m.ρ) (hδ : 0 < m.δ)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ) (x : ℝ) (hx : 0 ≤ x) (j : Fin 2) :
    (∀ᵐ ω ∂(Pcond P S j), Zl m (S := S) x ω < ⊤) ∧
      Integrable (fun ω => (Zl m (S := S) x ω).toReal) (Pcond P S j) := by
  have hR := reg_of m P S hS
  have hZm := Zl_meas m hR x
  have hZ := Zl_mean m hS hρ hδ hA21 x hx j
  have hZne : ∫⁻ ω, Zl m (S := S) x ω ∂(Pcond P S j) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ
  exact ⟨ae_lt_top hZm hZne, integrable_toReal_of_lintegral_ne_top hZm.aemeasurable hZne⟩

lemma payoff_int (hS : IsSetting m P S) (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (x : ℝ) (hx : 0 ≤ x) (j : Fin 2)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime S.ℱ τ) :
    Integrable (stopPayoff m S Q x τ) (Pcond P S j) := by
  have hR := reg_of m P S hS
  haveI := pcond_prob m hS j
  have hρδ : 0 < m.ρ + m.δ := by linarith
  obtain ⟨hlt, hZi⟩ := Zl_ae m hS hρ hδ hA21 x hx j
  refine Integrable.mono' ((integrable_const (C0 m Q + m.κ)).add (hZi.const_mul (2 * m.c)))
    (payoff_meas m hR Q x τ hτ).aestronglyMeasurable ?_
  filter_upwards [hlt] with ω hω
  rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
  have h1 := payoff_ge m hR hρδ hc hκ hφ hζ Q hQ x hx τ ω hω
  have h2 := payoff_le m hR hρδ hc hκ hφ hζ Q hQ x hx τ ω hω
  have h3 : 0 ≤ (Zl m (S := S) x ω).toReal := ENNReal.toReal_nonneg
  have h4 := C0_nonneg m Q
  constructor <;> nlinarith

end Anti


/-! ## Immediate dip after a stopping time -/

/-- dyadic ceiling of a time -/
noncomputable def cup (p : ℕ) (s : ℝ≥0) : ℝ≥0 := ((⌈(s : ℝ) * 2 ^ p⌉₊ : ℕ) : ℝ≥0) / 2 ^ p

/-- dyadic floor of a time -/
noncomputable def flo (p : ℕ) (t : ℝ≥0) : ℝ≥0 := ((⌊(t : ℝ) * 2 ^ p⌋₊ : ℕ) : ℝ≥0) / 2 ^ p

lemma cup_coe (p : ℕ) (s : ℝ≥0) : (cup p s : ℝ) = (⌈(s : ℝ) * 2 ^ p⌉₊ : ℝ) / 2 ^ p := by
  unfold cup; push_cast; rfl

lemma cup_ge (p : ℕ) (s : ℝ≥0) : s ≤ cup p s := by
  rw [← NNReal.coe_le_coe, cup_coe, le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

lemma cup_lt (p : ℕ) (s : ℝ≥0) : (cup p s : ℝ) < s + 1 / 2 ^ p := by
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  rw [cup_coe, div_lt_iff₀ h2, add_mul, one_div, inv_mul_cancel₀ h2.ne']
  exact Nat.ceil_lt_add_one (by positivity)

lemma flo_le (p : ℕ) (t : ℝ≥0) : flo p t ≤ t := by
  rw [← NNReal.coe_le_coe]
  unfold flo
  push_cast
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

lemma cup_le_iff (p : ℕ) (s t : ℝ≥0) : cup p s ≤ t ↔ s ≤ flo p t := by
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, cup_coe]
  unfold flo
  push_cast
  rw [div_le_iff₀ h2, le_div_iff₀ h2, ← Nat.le_floor_iff (by positivity), Nat.ceil_le]

/-- dyadic upper approximation of a random time -/
noncomputable def upT (p : ℕ) (T : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 := (T ω).map (cup p)

lemma upT_stop {S : Setting Ω} (p : ℕ) {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime S.ℱ T) :
    IsStoppingTime S.ℱ (upT p T) := by
  intro t
  have he : {ω | upT p T ω ≤ (t : WithTop ℝ≥0)} = {ω | T ω ≤ ((flo p t : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    unfold upT
    cases T ω with
    | top => rw [WithTop.map_top]; exact iff_of_false (WithTop.not_top_le_coe _) (WithTop.not_top_le_coe _)
    | coe s => rw [WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_le_coe, cup_le_iff]
  rw [he]
  exact S.ℱ.mono (flo_le p t) _ (hT _)

lemma upT_dyadic (p : ℕ) (T : Ω → WithTop ℝ≥0) (ω : Ω) (s : ℝ≥0) (h : upT p T ω = s) :
    ∃ k : ℕ, s = (k : ℝ≥0) / 2 ^ p := by
  unfold upT at h
  cases hT : T ω with
  | top => rw [hT, WithTop.map_top] at h; exact absurd h.symm WithTop.coe_ne_top
  | coe u =>
    rw [hT, WithTop.map_coe] at h
    exact ⟨_, (WithTop.coe_inj.mp h).symm⟩

lemma upT_ne_top (p : ℕ) (T : Ω → WithTop ℝ≥0) (ω : Ω) : upT p T ω ≠ ⊤ ↔ T ω ≠ ⊤ := by
  unfold upT
  cases T ω with
  | top => rw [WithTop.map_top]
  | coe s => rw [WithTop.map_coe]; exact iff_of_true WithTop.coe_ne_top WithTop.coe_ne_top

lemma upT_untop (p : ℕ) (T : Ω → WithTop ℝ≥0) (ω : Ω) (h : T ω ≠ ⊤) :
    (upT p T ω).untopD 0 = cup p ((T ω).untopD 0) := by
  unfold upT
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp h
  rw [← hs, WithTop.map_coe, WithTop.untopD_coe, WithTop.untopD_coe]


lemma cup_tendsto (s : ℝ≥0) : Tendsto (fun p : ℕ => cup p s) atTop (𝓝 s) := by
  rw [← NNReal.tendsto_coe]
  have h0 : Tendsto (fun p : ℕ => (s : ℝ) + 1 / 2 ^ p) atTop (𝓝 ((s : ℝ) + 0)) := by
    refine tendsto_const_nhds.add ?_
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  rw [add_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun p => NNReal.coe_le_coe.2 (cup_ge p s)) (fun p => (cup_lt p s).le)

section DyApprox
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

/-- truncated dyadic ceiling -/
noncomputable def sigN (M : ℕ → ℕ) (τ : Ω → WithTop ℝ≥0) (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  min (upT n τ ω) ((((M n : ℝ≥0) / 2 ^ n : ℝ≥0)) : WithTop ℝ≥0)

lemma sigN_stop (M : ℕ → ℕ) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime S.ℱ τ) (n : ℕ) :
    IsStoppingTime S.ℱ (sigN M τ n) :=
  (upT_stop n hτ).min (isStoppingTime_const _ _)

lemma sigN_grid (M : ℕ → ℕ) (τ : Ω → WithTop ℝ≥0) (n : ℕ) (ω : Ω) :
    ∃ k ≤ M n, sigN M τ n ω = (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0) := by
  unfold sigN
  rcases le_total (upT n τ ω) ((((M n : ℝ≥0) / 2 ^ n : ℝ≥0)) : WithTop ℝ≥0) with h | h
  · rw [min_eq_left h]
    have hne : upT n τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top h
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne
    obtain ⟨k, hk⟩ := upT_dyadic n τ ω s hs.symm
    refine ⟨k, ?_, by rw [← hs, hk]⟩
    rw [← hs, hk, WithTop.coe_le_coe, div_le_div_iff_of_pos_right (by positivity)] at h
    exact_mod_cast h
  · rw [min_eq_right h]; exact ⟨M n, le_rfl, rfl⟩

/-- pointwise convergence of the payoff along the truncated dyadic ceilings -/
lemma sigN_payoff_tendsto (hR : Reg S) (hρδ : 0 < m.ρ + m.δ) (Q : Fin 2 → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (M : ℕ → ℕ) (hM : Tendsto (fun n => ((M n : ℝ≥0) / 2 ^ n : ℝ≥0)) atTop atTop)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) (hZ : Zl m (S := S) x ω < ⊤) :
    Tendsto (fun n => stopPayoff m S Q x (sigN M τ n) ω) atTop
      (𝓝 (stopPayoff m S Q x τ ω)) := by
  have hrun : IntegrableOn (fun t => runCost m S Q x t ω) (Ioi 0) := by
    rw [runCost_eq]
    exact (hEf_int m hR hρδ Q ω).sub ((gD_int m hR x hx ω hZ).const_mul _)
  have hGc : Continuous fun s : ℝ≥0 => Gs m (S := S) Q x s ω := by
    have := intervalIntegral.continuous_primitive (fun a b => runCost_ii m hR Q x ω a b) 0
    unfold Gs
    exact (this.comp NNReal.continuous_coe).add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)))
  have hpay : ∀ s : ℝ≥0, ∀ σ : Ω → WithTop ℝ≥0, σ ω = (s : WithTop ℝ≥0) →
      stopPayoff m S Q x σ ω = Gs m (S := S) Q x s ω := by
    intro s σ h; unfold stopPayoff Gs; rw [h]
  cases hτ : τ ω with
  | top =>
    have hs : ∀ n, sigN M τ n ω = ((((M n : ℝ≥0) / 2 ^ n : ℝ≥0)) : WithTop ℝ≥0) := by
      intro n; unfold sigN upT; rw [hτ, WithTop.map_top]; exact min_eq_right le_top
    have hlim : stopPayoff m S Q x τ ω = ∫ t in Ioi (0 : ℝ), runCost m S Q x t ω := by
      unfold stopPayoff; rw [hτ]
    rw [hlim]
    simp_rw [fun n => hpay _ _ (hs n)]
    unfold Gs
    have hb : Tendsto (fun n => ((((M n : ℝ≥0) / 2 ^ n : ℝ≥0)) : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.2 hM
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 hrun hb
    have h2 : Tendsto (fun n => m.κ * Real.exp (-(m.ρ + m.δ) *
        ((((M n : ℝ≥0) / 2 ^ n : ℝ≥0)) : ℝ))) atTop (𝓝 (m.κ * 0)) := by
      refine tendsto_const_nhds.mul ?_
      refine Real.tendsto_exp_atBot.comp ?_
      exact tendsto_neg_atTop_atBot.comp (hb.const_mul_atTop hρδ) |>.congr fun n => by
        simp only [Function.comp]; ring
    rw [mul_zero] at h2
    simpa using h1.add h2
  | coe t =>
    rw [hpay t τ hτ]
    have hev : ∀ᶠ n in atTop, sigN M τ n ω = ((cup n t : ℝ≥0) : WithTop ℝ≥0) := by
      have hbig := hM.eventually_ge_atTop (t + 1)
      filter_upwards [hbig] with n hn
      unfold sigN upT
      rw [hτ, WithTop.map_coe]
      refine min_eq_left ?_
      rw [WithTop.coe_le_coe]
      have := cup_lt n t
      have h2 : (1 : ℝ) / 2 ^ n ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      rw [← NNReal.coe_le_coe]
      have := NNReal.coe_le_coe.2 hn
      push_cast at this ⊢
      linarith
    have hconv : Tendsto (fun n => Gs m (S := S) Q x (cup n t) ω) atTop
        (𝓝 (Gs m (S := S) Q x t ω)) := (hGc.tendsto t).comp (cup_tendsto t)
    refine hconv.congr' ?_
    filter_upwards [hev] with n hn
    exact (hpay _ _ hn).symm

end DyApprox

section DyApprox2
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

theorem da_main (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (x : ℝ) (hx : 0 ≤ x) (i : Fin 2)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime S.ℱ τ) (M : ℕ → ℕ)
    (hM : Tendsto (fun n => (M n : ℝ) / 2 ^ n) atTop atTop) :
    ∃ σ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime S.ℱ (σ n)) ∧
      (∀ n ω, ∃ k ≤ M n, σ n ω = (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0)) ∧
      Tendsto (fun n => ∫ ω, stopPayoff m S Q x (σ n) ω ∂(Pcond P S i)) atTop
        (𝓝 (∫ ω, stopPayoff m S Q x τ ω ∂(Pcond P S i))) := by
  have hR := reg_of m P S hS
  have hρδ : 0 < m.ρ + m.δ := by linarith
  have hM' : Tendsto (fun n => ((M n : ℝ≥0) / 2 ^ n : ℝ≥0)) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    refine hM.congr fun n => ?_
    push_cast; rfl
  refine ⟨sigN M τ, sigN_stop M τ hτ, sigN_grid M τ, ?_⟩
  obtain ⟨hlt, hZi⟩ := Zl_ae m hS hρ hδ hA21 x hx i
  haveI := pcond_prob m hS i
  refine tendsto_integral_of_dominated_convergence
    (fun ω => C0 m Q + m.κ + 2 * m.c * (Zl m (S := S) x ω).toReal)
    (fun n => (payoff_meas m hR Q x _ (sigN_stop M τ hτ n)).aestronglyMeasurable)
    ((integrable_const _).add (hZi.const_mul _)) (fun n => ?_) ?_
  · filter_upwards [hlt] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    have h1 := payoff_ge m hR hρδ hc hκ hφ hζ Q hQ x hx (sigN M τ n) ω hω
    have h2 := payoff_le m hR hρδ hc hκ hφ hζ Q hQ x hx (sigN M τ n) ω hω
    have h3 : 0 ≤ (Zl m (S := S) x ω).toReal := ENNReal.toReal_nonneg
    have h4 := C0_nonneg m Q
    constructor <;> nlinarith
  · filter_upwards [hlt] with ω hω
    exact sigN_payoff_tendsto m hR hρδ Q x hx M hM' τ ω hω

end DyApprox2
end MFIrrevDA

open MFIrrev.Equilibrium in
theorem solution (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (x : ℝ) (hx : 0 ≤ x) (i : Fin 2)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime S.ℱ τ) (M : ℕ → ℕ)
    (hM : Tendsto (fun n => (M n : ℝ) / 2 ^ n) atTop atTop) :
    ∃ σ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime S.ℱ (σ n)) ∧
      (∀ n ω, ∃ k ≤ M n, σ n ω = (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0)) ∧
      Tendsto (fun n => ∫ ω, stopPayoff m S Q x (σ n) ω ∂(Pcond P S i)) atTop
        (𝓝 (∫ ω, stopPayoff m S Q x τ ω ∂(Pcond P S i))) :=
  MFIrrevDA.da_main m hρ hδ hc hκ hφ hζ hA21 hS Q hQ x hx i τ hτ M hM
