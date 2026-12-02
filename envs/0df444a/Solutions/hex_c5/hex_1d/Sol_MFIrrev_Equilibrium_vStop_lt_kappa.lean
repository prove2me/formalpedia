-- Prove2me | solution 1 for MFIrrev.Equilibrium.vStop_lt_kappa
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:01:02.323154+00:00
-- url     : https://prove2.me/submissions/12f2755f-9375-468d-bc42-5d618783cc7e

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_e4.hex_05.Thm_MFIrrev_Equilibrium_ito_exponential_le_one

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevVLT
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

section LT
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

/-- integrand of the integrated-by-parts payoff -/
noncomputable def Ff (Q : Fin 2 → ℝ) (y : ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(m.ρ + m.δ) * t) *
    (eta m Q (S.ε t.toNNReal ω) - 2 * m.c * Xbar m S y t.toNNReal ω - (m.ρ + m.δ) * m.κ)

lemma Ff_meas (hR : Reg S) (Q : Fin 2 → ℝ) (y : ℝ) :
    Measurable fun p : ℝ × Ω => Ff m (S := S) Q y p.1 p.2 := by
  unfold Ff
  have h1 := epsG_meas S hR.adapt hR.rc (eta m Q)
  have h2 := (Xbar_meas m hR y).comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have h3 : Measurable fun p : ℝ × Ω => Real.exp (-(m.ρ + m.δ) * p.1) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_fst)
  exact h3.mul ((h1.sub (measurable_const.mul h2)).sub measurable_const)

lemma Ff_ii (hR : Reg S) (Q : Fin 2 → ℝ) (y : ℝ) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun t => Ff m (S := S) Q y t ω) volume a b := by
  have he : Continuous fun t : ℝ => Real.exp (-(m.ρ + m.δ) * t) := by fun_prop
  have hX : Continuous fun t : ℝ => Xbar m S y t.toNNReal ω :=
    (Xbar_cont m hR y ω).comp continuous_real_toNNReal
  have hη : IntervalIntegrable (fun t : ℝ => eta m Q (S.ε t.toNNReal ω)) volume a b :=
    intervalIntegrable_of_bdd (epsG_path hR (eta m Q) ω) _ (fun t => epsG_bdd (eta m Q) _) a b
  have : (fun t => Ff m (S := S) Q y t ω) = fun t => Real.exp (-(m.ρ + m.δ) * t) *
      eta m Q (S.ε t.toNNReal ω) - Real.exp (-(m.ρ + m.δ) * t) *
      (2 * m.c * Xbar m S y t.toNNReal ω + (m.ρ + m.δ) * m.κ) := by
    funext t; unfold Ff; ring
  rw [this]
  exact (hη.continuousOn_mul he.continuousOn).sub
    ((he.mul (continuous_const.mul hX |>.add continuous_const)).intervalIntegrable a b)

lemma exp_int (r : ℝ) (hr : r ≠ 0) (h : ℝ) :
    ∫ t in (0 : ℝ)..h, Real.exp (-r * t) = (1 - Real.exp (-r * h)) / r := by
  have := intervalIntegral.integral_comp_mul_left (a := 0) (b := h) Real.exp (c := -r) (neg_ne_zero.2 hr)
  rw [this, integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

lemma payoff_det (hR : Reg S) (Q : Fin 2 → ℝ) (y : ℝ) (hρδ : 0 < m.ρ + m.δ) (h : ℝ) (hh : 0 ≤ h)
    (ω : Ω) :
    stopPayoff m S Q y (fun _ => ((h.toNNReal : ℝ≥0) : WithTop ℝ≥0)) ω
      = m.κ + ∫ t in (0 : ℝ)..h, Ff m (S := S) Q y t ω := by
  unfold stopPayoff
  simp only [Real.coe_toNNReal _ hh]
  have hrc : (fun t => runCost m S Q y t ω) = fun t => Ff m (S := S) Q y t ω
      + (m.ρ + m.δ) * m.κ * Real.exp (-(m.ρ + m.δ) * t) := by
    funext t; unfold runCost Ff; ring
  rw [hrc, intervalIntegral.integral_add (Ff_ii m hR Q y ω 0 h)
    ((Continuous.intervalIntegrable (by fun_prop) 0 h)), intervalIntegral.integral_const_mul,
    exp_int _ hρδ.ne' h]
  field_simp
  ring

/-- the expected deterministic-time payoff -/
noncomputable def Ih (Q : Fin 2 → ℝ) (y h : ℝ) (ω : Ω) : ℝ := ∫ t in (0 : ℝ)..h, Ff m (S := S) Q y t ω

lemma Ih_meas (hR : Reg S) (Q : Fin 2 → ℝ) (y h : ℝ) (hh : 0 ≤ h) :
    Measurable (Ih m (S := S) Q y h) := by
  unfold Ih
  simp_rw [intervalIntegral.integral_of_le hh]
  have hsm : StronglyMeasurable (Function.uncurry fun (ω : Ω) (t : ℝ) => Ff m (S := S) Q y t ω) :=
    ((Ff_meas m hR Q y).comp measurable_swap).stronglyMeasurable
  exact (hsm.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) h))).measurable

lemma Ff_le (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hρδ : 0 < m.ρ + m.δ) (hc : 0 < m.c) (hκ : 0 < m.κ) (y : ℝ) (hy : 0 ≤ y) (t : ℝ)
    (ht : 0 ≤ t) (ω : Ω) : Ff m (S := S) Q y t ω ≤ |eta m Q 0| + |eta m Q 1| := by
  unfold Ff
  have hX : 0 ≤ Xbar m S y t.toNNReal ω := by unfold Xbar; positivity
  have he1 : Real.exp (-(m.ρ + m.δ) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have he0 := Real.exp_pos (-(m.ρ + m.δ) * t)
  have hη := eta_pos m hφ hζ Q hQ (S.ε t.toNNReal ω)
  have hb := epsG_bdd (eta m Q) (S.ε t.toNNReal ω)
  have hrk : 0 < (m.ρ + m.δ) * m.κ := by positivity
  have h1 : eta m Q (S.ε t.toNNReal ω) - 2 * m.c * Xbar m S y t.toNNReal ω - (m.ρ + m.δ) * m.κ
      ≤ eta m Q (S.ε t.toNNReal ω) := by nlinarith
  calc Real.exp (-(m.ρ + m.δ) * t) * (eta m Q (S.ε t.toNNReal ω) - 2 * m.c *
        Xbar m S y t.toNNReal ω - (m.ρ + m.δ) * m.κ)
      ≤ Real.exp (-(m.ρ + m.δ) * t) * eta m Q (S.ε t.toNNReal ω) :=
        mul_le_mul_of_nonneg_left h1 he0.le
    _ ≤ 1 * eta m Q (S.ε t.toNNReal ω) := mul_le_mul_of_nonneg_right he1 hη.le
    _ ≤ _ := by rw [one_mul]; exact le_trans (le_abs_self _) hb


lemma Ih_int (hS : IsSetting m P S) (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (Q : Fin 2 → ℝ) (y h : ℝ) (hy : 0 ≤ y) (hh : 0 ≤ h) (i : Fin 2) :
    Integrable (Ih m (S := S) Q y h) (Pcond P S i) := by
  have hR := reg_of m P S hS
  haveI := pcond_prob m hS i
  have hZm := Zl_meas m hR y
  have hZ := Zl_mean m hS hρ hδ hA21 y hy i
  have hZne : ∫⁻ ω, Zl m (S := S) y ω ∂(Pcond P S i) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ
  have hlt := ae_lt_top hZm hZne
  have hZi := integrable_toReal_of_lintegral_ne_top hZm.aemeasurable hZne
  set K1 := |eta m Q 0| + |eta m Q 1| + |(m.ρ + m.δ) * m.κ| with hK1
  refine Integrable.mono' ((integrable_const (h * K1)).add (hZi.const_mul (2 * m.c)))
    (Ih_meas m hR Q y h hh).aestronglyMeasurable ?_
  filter_upwards [hlt] with ω hω
  have hgc : Continuous fun t => gD m (S := S) y t ω := by
    unfold gD
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((Xbar_cont m hR y ω).comp continuous_real_toNNReal)
  have hg0 : ∀ t, 0 ≤ gD m (S := S) y t ω := fun t => gD_nonneg m y hy t ω
  have hgi : IntegrableOn (fun t => gD m (S := S) y t ω) (Ioi 0) := by
    refine ⟨hgc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)]
    exact hω
  have hZr : (Zl m (S := S) y ω).toReal = ∫ t in Ioi (0 : ℝ), gD m (S := S) y t ω := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0) hgc.aestronglyMeasurable]
    rfl
  have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) h, ‖Ff m (S := S) Q y t ω‖ ≤ K1 + 2 * m.c * gD m (S := S) y t ω := by
    intro t ht
    rw [Set.uIcc_of_le hh] at ht
    have he1 : Real.exp (-(m.ρ + m.δ) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    have he0 := Real.exp_pos (-(m.ρ + m.δ) * t)
    have hb := epsG_bdd (eta m Q) (S.ε t.toNNReal ω)
    have hX : 0 ≤ Xbar m S y t.toNNReal ω := by unfold Xbar; positivity
    rw [Real.norm_eq_abs]
    unfold Ff gD
    have e : Real.exp (-(m.ρ + m.δ) * t) * (eta m Q (S.ε t.toNNReal ω) - 2 * m.c *
        Xbar m S y t.toNNReal ω - (m.ρ + m.δ) * m.κ) = Real.exp (-(m.ρ + m.δ) * t) *
        (eta m Q (S.ε t.toNNReal ω) - (m.ρ + m.δ) * m.κ) - 2 * m.c *
        (Real.exp (-(m.ρ + m.δ) * t) * Xbar m S y t.toNNReal ω) := by ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos he0]
      calc Real.exp (-(m.ρ + m.δ) * t) * |eta m Q (S.ε t.toNNReal ω) - (m.ρ + m.δ) * m.κ|
          ≤ 1 * |eta m Q (S.ε t.toNNReal ω) - (m.ρ + m.δ) * m.κ| :=
            mul_le_mul_of_nonneg_right he1 (abs_nonneg _)
        _ ≤ K1 := by rw [one_mul, hK1]; exact (abs_sub _ _).trans (by linarith)
    · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * m.c),
        abs_of_nonneg (mul_nonneg he0.le hX)]
  have hgii : IntervalIntegrable (fun t => gD m (S := S) y t ω) volume 0 h := hgc.intervalIntegrable _ _
  calc ‖Ih m (S := S) Q y h ω‖ ≤ ∫ t in (0 : ℝ)..h, (K1 + 2 * m.c * gD m (S := S) y t ω) := by
        unfold Ih
        refine intervalIntegral.norm_integral_le_of_norm_le hh
          (Eventually.of_forall fun t ht => hpt t ?_) (intervalIntegrable_const.add (hgii.const_mul _))
        rw [Set.uIcc_of_le hh]; exact Set.Ioc_subset_Icc_self ht
    _ = h * K1 + 2 * m.c * ∫ t in (0 : ℝ)..h, gD m (S := S) y t ω := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (hgii.const_mul _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero]
    _ ≤ h * K1 + 2 * m.c * (Zl m (S := S) y ω).toReal := by
        gcongr
        rw [hZr, intervalIntegral.integral_of_le hh]
        exact setIntegral_mono_set hgi (Eventually.of_forall hg0) Ioc_subset_Ioi_self.eventuallyLE


lemma Xbar_zero (hS : IsSetting m P S) (y : ℝ) (ω : Ω) : Xbar m S y 0 ω = y := by
  unfold Xbar sigSqInt
  have h0 : S.M 0 ω = 0 := hS.2.2.2.2.2.2.2.2.2 ω
  simp [h0]

/-- the normalized deterministic-time payoff converges to its value at time `0` -/
lemma avg_lim (hS : IsSetting m P S) (Q : Fin 2 → ℝ) (y : ℝ) (j : Fin 2) (ω : Ω)
    (hω : S.ε 0 ω = j) :
    Tendsto (fun n : ℕ => Ih m (S := S) Q y (1 / ((n : ℝ) + 1)) ω / (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (eta m Q j - 2 * m.c * y - (m.ρ + m.δ) * m.κ)) := by
  have hR := reg_of m P S hS
  obtain ⟨h0, hh0, hconst⟩ := hR.rc ω 0
  set φ : ℝ → ℝ := fun t => Real.exp (-(m.ρ + m.δ) * t) *
    (eta m Q j - 2 * m.c * Xbar m S y t.toNNReal ω - (m.ρ + m.δ) * m.κ) with hφ
  have hφc : Continuous φ := by
    have := (Xbar_cont m hR y ω).comp continuous_real_toNNReal
    simp only [hφ]; fun_prop
  have hφ0 : φ 0 = eta m Q j - 2 * m.c * y - (m.ρ + m.δ) * m.κ := by
    simp only [hφ, mul_zero, Real.exp_zero, one_mul, Real.toNNReal_zero, Xbar_zero m hS]
  have hder : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, φ x) (φ 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hφc.intervalIntegrable _ _)
      (hφc.stronglyMeasurableAtFilter _ _) hφc.continuousAt
  have hsl := hder.tendsto_slope
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => by simp only [mem_compl_iff, mem_singleton_iff]; positivity
  have hcomp := hsl.comp hseq
  rw [← hφ0]
  refine hcomp.congr' ?_
  -- for small `h` the regime is frozen at `j`
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < h0 from hh0)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hsmall : 1 / ((n : ℝ) + 1) < h0 := by
    have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    linarith
  simp only [Function.comp, slope_def_field, sub_zero, intervalIntegral.integral_same]
  unfold Ih
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hpos.le] at ht
  have ht0 : (0 : ℝ≥0) ≤ t.toNNReal := zero_le
  have hth : t.toNNReal < 0 + h0 := by
    rw [zero_add, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht.1]; linarith [ht.2]
  have he : S.ε t.toNNReal ω = j := by rw [hconst _ ht0 hth, hω]
  simp only [Ff, hφ, he]

end LT

open MFIrrev.Equilibrium in
theorem lt_main (m : Params) (hδ : 0 < m.δ) (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ)
    (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) :
    ∀ j, ∀ y : ℝ, 0 < y → eta m Q j - 2 * m.c * y - (m.ρ + m.δ) * m.κ < 0 →
      vStop m P S Q y j < m.κ := by
  intro j y hy hneg
  have hR := reg_of m P S hS
  haveI := pcond_prob m hS j
  have hρδ : 0 < m.ρ + m.δ := by linarith
  set g0 := eta m Q j - 2 * m.c * y - (m.ρ + m.δ) * m.κ with hg0
  set K2 := |eta m Q 0| + |eta m Q 1| with hK2
  set hs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hhs
  have hspos : ∀ n, 0 < hs n := fun n => by simp only [hhs]; positivity
  -- the expected payoff of a deterministic time
  have hpay : ∀ n, ∫ ω, stopPayoff m S Q y (fun _ => (((hs n).toNNReal : ℝ≥0) : WithTop ℝ≥0)) ω
      ∂(Pcond P S j) = m.κ + ∫ ω, Ih m (S := S) Q y (hs n) ω ∂(Pcond P S j) := by
    intro n
    simp_rw [payoff_det m hR Q y hρδ (hs n) (hspos n).le]
    change ∫ ω, m.κ + Ih m (S := S) Q y (hs n) ω ∂(Pcond P S j) = _
    rw [integral_add (integrable_const _) (Ih_int m hS hρ hδ hc hA21 Q y (hs n) hy.le
      (hspos n).le j), integral_const]
    simp
  -- some deterministic time beats immediate stopping
  have hex : ∃ n, ∫ ω, Ih m (S := S) Q y (hs n) ω ∂(Pcond P S j) < 0 := by
    by_contra hcon
    push Not at hcon
    set U : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (K2 - Ih m (S := S) Q y (hs n) ω / hs n)
      with hU
    have hIle : ∀ n ω, Ih m (S := S) Q y (hs n) ω / hs n ≤ K2 := by
      intro n ω
      rw [div_le_iff₀ (hspos n)]
      unfold Ih
      have := intervalIntegral.integral_mono_on (hspos n).le (Ff_ii m hR Q y ω 0 (hs n))
        (intervalIntegrable_const (c := K2))
        (fun t ht => Ff_le m Q hQ hφ hζ hρδ hc hκ y hy.le t ht.1 ω)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
      linarith
    have hUint : ∀ n, ∫⁻ ω, U n ω ∂(Pcond P S j) ≤ ENNReal.ofReal K2 := by
      intro n
      have hi := Ih_int m hS hρ hδ hc hA21 Q y (hs n) hy.le (hspos n).le j
      have hi2 : Integrable (fun ω => K2 - Ih m (S := S) Q y (hs n) ω / hs n) (Pcond P S j) :=
        (integrable_const _).sub (hi.div_const _)
      rw [show (fun ω => U n ω) = fun ω => ENNReal.ofReal (K2 - Ih m (S := S) Q y (hs n) ω / hs n)
        from rfl, ← ofReal_integral_eq_lintegral_ofReal hi2
        (Eventually.of_forall fun ω => sub_nonneg.2 (hIle n ω))]
      apply ENNReal.ofReal_le_ofReal
      rw [integral_sub (integrable_const _) (hi.div_const _), integral_const, integral_div]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      have := div_nonneg (hcon n) (hspos n).le
      linarith
    have hlim : ∀ᵐ ω ∂(Pcond P S j), Tendsto (fun n => U n ω) atTop (𝓝 (ENNReal.ofReal (K2 - g0))) := by
      have hA : MeasurableSet (S.ε 0 ⁻¹' {j}) := ((hR.adapt 0).mono (S.ℱ.le 0) le_rfl) (measurableSet_singleton j)
      filter_upwards [ae_cond_mem hA] with ω hω
      have := avg_lim m hS Q y j ω hω
      exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub this)
    have hUm : ∀ n, AEMeasurable (U n) (Pcond P S j) := fun n =>
      (ENNReal.measurable_ofReal.comp (measurable_const.sub
        ((Ih_meas m hR Q y (hs n) (hspos n).le).div_const _))).aemeasurable
    have hF := lintegral_liminf_le' (u := atTop) hUm
    have hL : ∫⁻ ω, liminf (fun n => U n ω) atTop ∂(Pcond P S j) = ENNReal.ofReal (K2 - g0) := by
      rw [lintegral_congr_ae (hlim.mono fun ω hω => hω.liminf_eq), lintegral_const,
        measure_univ, mul_one]
    have hR2 : liminf (fun n => ∫⁻ ω, U n ω ∂(Pcond P S j)) atTop ≤ ENNReal.ofReal K2 :=
      liminf_le_of_frequently_le' (Frequently.of_forall hUint)
    have := hL ▸ hF
    have h3 : ENNReal.ofReal (K2 - g0) ≤ ENNReal.ofReal K2 := this.trans hR2
    have hK2 : 0 ≤ K2 := by positivity
    rw [ENNReal.ofReal_le_ofReal_iff hK2] at h3
    linarith
  obtain ⟨n, hn⟩ := hex
  -- `v ≤` the deterministic-time payoff
  have hlow : ∀ τ : {τ : Ω → WithTop ℝ≥0 // IsStoppingTime S.ℱ τ},
      -(2 * m.c * (y / (m.ρ + 2 * m.δ - smax m))) ≤
        ∫ ω, stopPayoff m S Q y τ.1 ω ∂(Pcond P S j) :=
    fun τ => payoff_int_ge m hS hρ hδ hc hκ hφ hζ hA21 Q hQ y hy.le j τ.1
  let τh : {τ : Ω → WithTop ℝ≥0 // IsStoppingTime S.ℱ τ} :=
    ⟨fun _ => (((hs n).toNNReal : ℝ≥0) : WithTop ℝ≥0), isStoppingTime_const S.ℱ _⟩
  have hle := ciInf_le ⟨_, by rintro _ ⟨τ, rfl⟩; exact hlow τ⟩ τh
  have : vStop m P S Q y j ≤ m.κ + ∫ ω, Ih m (S := S) Q y (hs n) ω ∂(Pcond P S j) := by
    unfold vStop; rw [← hpay n]; exact hle
  linarith

end MFIrrevVLT

open MeasureTheory ProbabilityTheory Filter Set MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) :
    ∀ j, ∀ y : ℝ, 0 < y → eta m Q j - 2 * m.c * y - (m.ρ + m.δ) * m.κ < 0 →
      vStop m P S Q y j < m.κ :=
  MFIrrevVLT.lt_main m hδ hρ hc hκ hφ hζ hA21 P S hS Q hQ
