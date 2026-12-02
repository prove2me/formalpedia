-- Prove2me | solution 1 for MFIrrev.Equilibrium.capacity_power_dynkin
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:51:27.824634+00:00
-- url     : https://prove2.me/submissions/2f990f92-344f-40a0-a783-08ac71fc19e6

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_33.hex_b9.Thm_MFIrrev_Equilibrium_ito_exp_martingale
import Theorems.hex_db.hex_1f.Thm_EthierKurtz_rightCont_martingale_stopped

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevDYN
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

section Dyn

/-- The regime path stopped at a deterministic time `u` is jointly measurable for any σ-algebra
that makes `ε_t`, `t ≤ u`, measurable. -/
lemma epsStop_meas {Ω' : Type} [m0 : MeasurableSpace Ω'] (ε : ℝ≥0 → Ω' → Fin 2) (u : ℝ≥0)
    (hA : ∀ t, t ≤ u → Measurable (ε t))
    (hrc : ∀ (ω : Ω') (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → ε s ω = ε t ω)
    (g : Fin 2 → ℝ) : Measurable (fun p : ℝ × Ω' => g (ε (min p.1.toNNReal u) p.2)) := by
  have hmeas : ∀ n : ℕ, Measurable (fun p : ℝ × Ω' => g (ε (min (kk n (fl n p.1)) u) p.2)) := by
    intro n
    have h1 : Measurable (fun q : ℕ × Ω' => g (ε (min (kk n q.1) u) q.2)) := by
      refine measurable_from_prod_countable_right
        (f := fun q : ℕ × Ω' => g (ε (min (kk n q.1) u) q.2)) (fun k => ?_)
      show Measurable fun y => g (ε (min (kk n k) u) y)
      exact (measurable_of_countable g).comp (hA _ (min_le_right _ _))
    have h2 : Measurable (fun p : ℝ × Ω' => (fl n p.1, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      unfold fl
      exact Nat.measurable_floor.comp ((measurable_const.mul measurable_id).comp measurable_fst)
    exact Measurable.comp (g := fun q : ℕ × Ω' => g (ε (min (kk n q.1) u) q.2))
      (f := fun p : ℝ × Ω' => (fl n p.1, p.2)) h1 h2
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]
  intro p
  apply tendsto_const_nhds.congr'
  rcases lt_or_ge p.1.toNNReal u with hlt | hge
  · obtain ⟨h, hh, hc⟩ := hrc p.2 p.1.toNNReal
    have hev1 : ∀ᶠ n : ℕ in atTop, kk n (fl n p.1) < u :=
      ((kk_tendsto p.1).mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hlt)
    have hev2 : ∀ᶠ n : ℕ in atTop, kk n (fl n p.1) < p.1.toNNReal + h :=
      ((kk_tendsto p.1).mono_right nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (lt_add_of_pos_right _ hh))
    filter_upwards [hev1, hev2] with n hn1 hn2
    show g (ε (min p.1.toNNReal u) p.2) = g (ε (min (kk n (fl n p.1)) u) p.2)
    rw [min_eq_left hn1.le, min_eq_left hlt.le,
      hc (kk n (fl n p.1)) (le_of_lt (by exact_mod_cast (kk_fl_bounds n p.1).1)) hn2]
  · refine Eventually.of_forall fun n => ?_
    have : u ≤ kk n (fl n p.1) :=
      hge.trans (le_of_lt (by exact_mod_cast (kk_fl_bounds n p.1).1))
    show g (ε (min p.1.toNNReal u) p.2) = g (ε (min (kk n (fl n p.1)) u) p.2)
    rw [min_eq_right this, min_eq_right hge]

/-- `ω ↦ ∫₀ᵘ g(ε_s ω) ds` is measurable for any σ-algebra making `ε_t`, `t ≤ u`, measurable. -/
lemma intStop_meas {Ω' : Type} [m0 : MeasurableSpace Ω'] (ε : ℝ≥0 → Ω' → Fin 2) (u : ℝ≥0)
    (hA : ∀ t, t ≤ u → Measurable (ε t))
    (hrc : ∀ (ω : Ω') (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → ε s ω = ε t ω)
    (g : Fin 2 → ℝ) :
    Measurable (fun ω => ∫ s in (0 : ℝ)..(u : ℝ), g (ε s.toNNReal ω)) := by
  have he : (fun ω => ∫ s in (0 : ℝ)..(u : ℝ), g (ε s.toNNReal ω)) =
      fun ω => ∫ s in Ioc (0 : ℝ) u, g (ε (min s.toNNReal u) ω) := by
    funext ω
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg u)]
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    have : s.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.2 hs.2
    simp only [min_eq_left this]
  rw [he]
  have hsm : StronglyMeasurable
      (Function.uncurry fun (ω : Ω') (s : ℝ) => g (ε (min s.toNNReal u) ω)) :=
    ((epsStop_meas ε u hA hrc g).comp measurable_swap).stronglyMeasurable
  exact (hsm.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) u))).measurable

/-- pull-out property of a martingale against a bounded `ℱ_i`-measurable factor -/
lemma mart_pull {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {H : Ω → ℝ} {i k : ℝ≥0} (hik : i ≤ k)
    (hH : StronglyMeasurable[ℱ i] H) (K : ℝ) (hK : ∀ ω, ‖H ω‖ ≤ K) :
    ∫ ω, H ω * N k ω ∂P = ∫ ω, H ω * N i ω ∂P := by
  have hHm : AEStronglyMeasurable H P := (hH.mono (ℱ.le i)).aestronglyMeasurable
  have hint : Integrable (H * N k) P :=
    (hN.integrable k).bdd_mul hHm (Eventually.of_forall hK)
  calc ∫ ω, H ω * N k ω ∂P = ∫ ω, (H * N k) ω ∂P := rfl
    _ = ∫ ω, (P[H * N k | ℱ i]) ω ∂P := (integral_condExp (ℱ.le i)).symm
    _ = ∫ ω, (H * P[N k | ℱ i]) ω ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hH hint (hN.integrable k))
    _ = ∫ ω, H ω * N i ω ∂P :=
        integral_congr_ae ((hN.condExp_ae_eq hik).mono fun ω h => by
          simp only [Pi.mul_apply, h])

variable (m : Params) {S : Setting Ω}

/-- the exponential martingale `ℰ^{(q)}_t = exp(q M_t − q²/2 ⟨M⟩_t)` -/
noncomputable def EE (S : Setting Ω) (q : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (q * S.M t ω - q ^ 2 / 2 * sigSqInt m S t ω)

/-- the finite-variation factor `D_t = exp(−(r+qδ)t + (q²+q)/2 ⟨M⟩_t)` -/
noncomputable def DD (S : Setting Ω) (q r : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-(r + q * m.δ) * t + (q ^ 2 + q) / 2 * sigSqInt m S t ω)

/-- `c_q(i) = r + qδ − (q²+q)/2 σ_i²` -/
noncomputable def cc (q r : ℝ) (i : Fin 2) : ℝ := r + q * m.δ - (q ^ 2 + q) / 2 * m.σ i ^ 2

noncomputable def KD (q r : ℝ) (T : ℝ≥0) : ℝ :=
  (|cc m q r 0| + |cc m q r 1|) *
    Real.exp (|r + q * m.δ| * T + |(q ^ 2 + q) / 2| * (smax m * T))

lemma pw_fac (S : Setting Ω) (q r : ℝ) (t : ℝ≥0) (ω : Ω) :
    Real.exp (-r * (t : ℝ)) * Xbar m S 1 t ω ^ q = EE m S q t ω * DD m S q r t ω := by
  unfold EE DD Xbar
  rw [one_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma DD_cont (hR : Reg S) (q r : ℝ) (ω : Ω) : Continuous fun t : ℝ≥0 => DD m S q r t ω := by
  unfold DD; have := sigSqInt_cont m hR ω; fun_prop

lemma EE_cont (hR : Reg S) (q : ℝ) (ω : Ω) : Continuous fun t : ℝ≥0 => EE m S q t ω := by
  unfold EE; have := sigSqInt_cont m hR ω; have := hR.Mcont ω; fun_prop

lemma EE_jm (hR : Reg S) (q : ℝ) : Measurable fun p : ℝ≥0 × Ω => EE m S q p.1 p.2 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t ω => EE m S q t ω)
    (EE_cont m hR q) (fun t => by
      unfold EE
      have := sigSqInt_meas m hR t
      have := hR.Mmeas t
      fun_prop)

lemma DD_jm (hR : Reg S) (q r : ℝ) : Measurable fun p : ℝ≥0 × Ω => DD m S q r p.1 p.2 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t ω => DD m S q r t ω)
    (DD_cont m hR q r) (fun t => by
      unfold DD
      have := sigSqInt_meas m hR t
      fun_prop)

lemma EE_pos (q : ℝ) (t : ℝ≥0) (ω : Ω) : 0 < EE m S q t ω := by unfold EE; positivity

lemma DD_pos (q r : ℝ) (t : ℝ≥0) (ω : Ω) : 0 < DD m S q r t ω := by unfold DD; positivity

lemma smax_nonneg : 0 ≤ smax m := le_max_of_le_left (sq_nonneg _)

lemma sig_nonneg (t : ℝ≥0) (ω : Ω) : 0 ≤ sigSqInt m S t ω := by
  unfold sigSqInt
  exact intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) (fun s _ => sq_nonneg _)

lemma DD_le (hR : Reg S) (q r : ℝ) (T t : ℝ≥0) (htT : t ≤ T) (ω : Ω) :
    DD m S q r t ω ≤ Real.exp (|r + q * m.δ| * T + |(q ^ 2 + q) / 2| * (smax m * T)) := by
  unfold DD
  apply Real.exp_le_exp.2
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
  have htT' : (t : ℝ) ≤ T := by exact_mod_cast htT
  have hS0 := sig_nonneg m (S := S) t ω
  have hST : sigSqInt m S t ω ≤ smax m * T :=
    (sigSqInt_le m hR t ω).trans (mul_le_mul_of_nonneg_left htT' (smax_nonneg m))
  set a := r + q * m.δ
  set k := (q ^ 2 + q) / 2
  have h1 : -a * t ≤ |a| * T := by
    have := neg_abs_le a
    have := abs_nonneg a
    nlinarith
  have h2 : k * sigSqInt m S t ω ≤ |k| * (smax m * T) := by
    have e1 := mul_le_mul_of_nonneg_right (le_abs_self k) hS0
    have e2 := mul_le_mul_of_nonneg_left hST (abs_nonneg k)
    linarith
  linarith

lemma ccD_le (hR : Reg S) (q r : ℝ) (T t : ℝ≥0) (htT : t ≤ T) (i : Fin 2) (ω : Ω) :
    |cc m q r i * DD m S q r t ω| ≤ KD m q r T := by
  rw [abs_mul, abs_of_pos (DD_pos m q r t ω)]
  exact mul_le_mul (epsG_bdd (cc m q r) i) (DD_le m hR q r T t htT ω)
    (DD_pos m q r t ω).le (by positivity)

lemma KD_nonneg (q r : ℝ) (T : ℝ≥0) : 0 ≤ KD m q r T := by unfold KD; positivity

/-- `Σ` has right derivative `σ²_{ε_x}`, exactly, on a right neighbourhood of `x`. -/
lemma sig_rderiv (hR : Reg S) (ω : Ω) (x : ℝ) (hx : 0 ≤ x) :
    ∃ h : ℝ, 0 < h ∧ ∀ y, x ≤ y → y < x + h →
      sigSqInt m S y.toNNReal ω =
        sigSqInt m S x.toNNReal ω + (y - x) * m.σ (S.ε x.toNNReal ω) ^ 2 := by
  obtain ⟨h, hh, hc⟩ := hR.rc ω x.toNNReal
  refine ⟨h, by exact_mod_cast hh, fun y hxy hy => ?_⟩
  have hy0 : 0 ≤ y := hx.trans hxy
  unfold sigSqInt
  rw [Real.coe_toNNReal _ hy0, Real.coe_toNNReal _ hx,
    ← intervalIntegral.integral_add_adjacent_intervals (sigSq_ii m hR ω 0 x)
      (sigSq_ii m hR ω x y)]
  congr 1
  rw [intervalIntegral.integral_congr (g := fun _ => m.σ (S.ε x.toNNReal ω) ^ 2)]
  · simp [intervalIntegral.integral_const, smul_eq_mul]
  · intro w hw
    rw [uIcc_of_le hxy] at hw
    simp only
    rw [hc w.toNNReal (Real.toNNReal_le_toNNReal hw.1)]
    have : w < x + h := lt_of_le_of_lt hw.2 hy
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hx.trans hw.1), NNReal.coe_add,
      Real.coe_toNNReal _ hx]
    exact this

lemma DD_rderiv (hR : Reg S) (q r : ℝ) (ω : Ω) (x : ℝ) (hx : 0 < x) :
    HasDerivWithinAt (fun y : ℝ => DD m S q r y.toNNReal ω)
      (-(cc m q r (S.ε x.toNNReal ω)) * DD m S q r x.toNNReal ω) (Ioi x) x := by
  obtain ⟨h, hh, hc⟩ := sig_rderiv m hR ω x hx.le
  have hd : HasDerivAt (fun y : ℝ =>
      Real.exp ((q ^ 2 + q) / 2 * (sigSqInt m S x.toNNReal ω - x * m.σ (S.ε x.toNNReal ω) ^ 2)
        + (-(r + q * m.δ) + (q ^ 2 + q) / 2 * m.σ (S.ε x.toNNReal ω) ^ 2) * y))
      (Real.exp ((q ^ 2 + q) / 2 * (sigSqInt m S x.toNNReal ω - x * m.σ (S.ε x.toNNReal ω) ^ 2)
        + (-(r + q * m.δ) + (q ^ 2 + q) / 2 * m.σ (S.ε x.toNNReal ω) ^ 2) * x)
        * ((-(r + q * m.δ) + (q ^ 2 + q) / 2 * m.σ (S.ε x.toNNReal ω) ^ 2) * 1)) x :=
    (((hasDerivAt_id' x).const_mul _).const_add _).exp
  have hfx : ∀ y, x ≤ y → y < x + h → DD m S q r y.toNNReal ω =
      Real.exp ((q ^ 2 + q) / 2 * (sigSqInt m S x.toNNReal ω - x * m.σ (S.ε x.toNNReal ω) ^ 2)
        + (-(r + q * m.δ) + (q ^ 2 + q) / 2 * m.σ (S.ε x.toNNReal ω) ^ 2) * y) := by
    intro y h1 h2
    unfold DD
    rw [hc y h1 h2, Real.coe_toNNReal _ (hx.le.trans h1)]
    congr 1; ring
  refine (hd.hasDerivWithinAt.congr_of_eventuallyEq ?_
    (hfx x le_rfl (by linarith))).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhdsGT (show x < x + h by linarith)] with y hy
    exact hfx y hy.1.le hy.2
  · rw [← hfx x le_rfl (by linarith)]; unfold cc; ring

lemma cc_ii (hR : Reg S) (q r : ℝ) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => cc m q r (S.ε u.toNNReal ω)) volume a b :=
  intervalIntegrable_of_bdd (epsG_path hR (cc m q r) ω) _ (fun _ => epsG_bdd (cc m q r) _) a b

lemma ccD_ii (hR : Reg S) (q r : ℝ) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω)
      volume a b :=
  (cc_ii m hR q r ω a b).mul_continuousOn
    ((DD_cont m hR q r ω).comp continuous_real_toNNReal).continuousOn

lemma ccDE_ii (hR : Reg S) (q r : ℝ) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω
      * EE m S q u.toNNReal ω) volume a b :=
  (ccD_ii m hR q r ω a b).mul_continuousOn
    ((EE_cont m hR q ω).comp continuous_real_toNNReal).continuousOn

/-- `D_s = 1 − ∫₀ˢ c_q(ε_u) D_u du` -/
lemma D_ftc (hR : Reg S) (q r : ℝ) (ω : Ω) (s : ℝ) (hs : 0 ≤ s) :
    DD m S q r s.toNNReal ω =
      1 - ∫ u in (0 : ℝ)..s, cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω := by
  have hcont : Continuous fun y : ℝ => DD m S q r y.toNNReal ω :=
    (DD_cont m hR q r ω).comp continuous_real_toNNReal
  have hii : IntervalIntegrable
      (fun u : ℝ => -(cc m q r (S.ε u.toNNReal ω)) * DD m S q r u.toNNReal ω) volume 0 s := by
    have := (ccD_ii m hR q r ω 0 s).neg
    refine this.congr (fun u _ => ?_)
    simp only [Pi.neg_apply]; ring
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs hcont.continuousOn
    (fun x hx => DD_rderiv m hR q r ω x hx.1) hii
  have h0 : DD m S q r (0 : ℝ).toNNReal ω = 1 := by
    unfold DD sigSqInt; simp
  rw [h0] at this
  have hneg : ∫ u in (0 : ℝ)..s, -(cc m q r (S.ε u.toNNReal ω)) * DD m S q r u.toNNReal ω =
      -∫ u in (0 : ℝ)..s, cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω := by
    rw [← intervalIntegral.integral_neg]; congr 1; funext u; ring
  linarith

/-- The pathwise identity behind Dynkin's formula. -/
lemma pw_main (hR : Reg S) (q r : ℝ) (ω : Ω) (t T : ℝ≥0) (htT : t ≤ T) :
    Real.exp (-r * (t : ℝ)) * Xbar m S 1 t ω ^ q +
      ∫ s in (0 : ℝ)..(t : ℝ), (r + q * m.δ - (q ^ 2 + q) / 2 * m.σ (S.ε s.toNNReal ω) ^ 2) *
        (Real.exp (-r * s) * Xbar m S 1 s.toNNReal ω ^ q)
    = EE m S q t ω + ∫ u in Ioc (0 : ℝ) T, (if u < (t : ℝ) then
        cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω *
          (EE m S q u.toNNReal ω - EE m S q t ω) else 0) := by
  have hint : ∫ s in (0 : ℝ)..(t : ℝ),
      (r + q * m.δ - (q ^ 2 + q) / 2 * m.σ (S.ε s.toNNReal ω) ^ 2) *
        (Real.exp (-r * s) * Xbar m S 1 s.toNNReal ω ^ q) =
      ∫ s in (0 : ℝ)..(t : ℝ), cc m q r (S.ε s.toNNReal ω) * DD m S q r s.toNNReal ω *
        EE m S q s.toNNReal ω := by
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
    have := pw_fac m S q r s.toNNReal ω
    rw [Real.coe_toNNReal _ hs.1] at this
    simp only [this, cc]; ring
  have hD := D_ftc m hR q r ω t t.coe_nonneg
  rw [Real.toNNReal_coe] at hD
  rw [pw_fac, hint, hD]
  have htT' : (t : ℝ) ≤ T := by exact_mod_cast htT
  have hset : ∫ u in Ioc (0 : ℝ) T, (if u < (t : ℝ) then
        cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω *
          (EE m S q u.toNNReal ω - EE m S q t ω) else 0) =
      ∫ u in (0 : ℝ)..(t : ℝ), cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω *
          (EE m S q u.toNNReal ω - EE m S q t ω) := by
    have e1 : (fun u : ℝ => if u < (t : ℝ) then
        cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω *
          (EE m S q u.toNNReal ω - EE m S q t ω) else 0) =
        (Iio (t : ℝ)).indicator (fun u => cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω *
          (EE m S q u.toNNReal ω - EE m S q t ω)) := by
      funext u
      by_cases hu : u < (t : ℝ) <;> simp [hu]
    rw [e1, setIntegral_indicator measurableSet_Iio,
      intervalIntegral.integral_of_le t.coe_nonneg, integral_Ioc_eq_integral_Ioo]
    rw [show Ioc (0 : ℝ) T ∩ Iio (t : ℝ) = Ioo 0 (t : ℝ) from ?_]
    ext u
    simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
  rw [hset]
  have hsplit : ∫ u in (0 : ℝ)..(t : ℝ), cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω *
          (EE m S q u.toNNReal ω - EE m S q t ω) =
      (∫ u in (0 : ℝ)..(t : ℝ), cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω *
          EE m S q u.toNNReal ω) -
      (∫ u in (0 : ℝ)..(t : ℝ), cc m q r (S.ε u.toNNReal ω) * DD m S q r u.toNNReal ω) *
          EE m S q t ω := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub
      (ccDE_ii m hR q r ω _ _) ((ccD_ii m hR q r ω _ _).mul_const _)]
    congr 1; funext u; ring
  rw [hsplit]
  ring

end Dyn

section DynMain
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma EE_zero (hS : IsSetting m P S) (q : ℝ) (ω : Ω) : EE m S q 0 ω = 1 := by
  unfold EE sigSqInt
  rw [hS.2.2.2.2.2.2.2.2.2 ω]
  simp

theorem dyn_main (hS : IsSetting m P S) (q r : ℝ) (j : Fin 2)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime S.ℱ τ)
    (T : ℝ≥0) (hτT : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0))
    (hE : Martingale (EE m S q) S.ℱ P)
    (hN : Martingale (stoppedProcess (EE m S q) τ) S.ℱ P) :
    ∫ ω, (Real.exp (-r * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) * Xbar m S 1 ((τ ω).untopD 0) ω ^ q +
      ∫ s in (0 : ℝ)..(((τ ω).untopD 0 : ℝ≥0) : ℝ),
        (r + q * m.δ - (q ^ 2 + q) / 2 * m.σ (S.ε s.toNNReal ω) ^ 2) *
          (Real.exp (-r * s) * Xbar m S 1 s.toNNReal ω ^ q)) ∂(Pcond P S j) = 1 := by
  haveI := hS.1
  have hR := reg_of m P S hS
  set N := stoppedProcess (EE m S q) τ with hN_def
  set A := S.ε 0 ⁻¹' {j} with hA_def
  have hAm0 : MeasurableSet[S.ℱ 0] A := (hR.adapt 0) (measurableSet_singleton j)
  have hAm : MeasurableSet A := S.ℱ.le 0 _ hAm0
  have hPA : 0 < P A := hS.2.2.2.2.1 j
  -- finiteness of τ
  have key : ∀ ω (t : ℝ≥0), τ ω ≤ (t : WithTop ℝ≥0) ↔ (τ ω).untopD 0 ≤ t := by
    intro ω t
    cases h : τ ω using WithTop.recTopCoe with
    | top =>
      have := hτT ω; rw [h] at this
      exact absurd this (not_le.2 (WithTop.coe_lt_top T))
    | coe a => rw [WithTop.untopD_coe, WithTop.coe_le_coe]
  have key2 : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ ω ↔ t ≤ (τ ω).untopD 0 := by
    intro ω t
    cases h : τ ω using WithTop.recTopCoe with
    | top =>
      have := hτT ω; rw [h] at this
      exact absurd this (not_le.2 (WithTop.coe_lt_top T))
    | coe a => rw [WithTop.untopD_coe, WithTop.coe_le_coe]
  have htT : ∀ ω, (τ ω).untopD 0 ≤ T := fun ω => (key ω T).1 (hτT ω)
  have hNT : ∀ ω, N T ω = EE m S q ((τ ω).untopD 0) ω := by
    intro ω
    rw [hN_def, stoppedProcess_eq_of_ge (hτT ω)]
    cases h : τ ω using WithTop.recTopCoe with
    | top =>
      have := hτT ω; rw [h] at this
      exact absurd this (not_le.2 (WithTop.coe_lt_top T))
    | coe a => rw [WithTop.untopD_coe]; rfl
  have hN0 : ∀ ω, N 0 ω = 1 := by
    intro ω
    rw [hN_def, stoppedProcess_eq_of_le (by simp)]
    exact EE_zero m hS q ω
  have hτm : Measurable fun ω => (τ ω).untopD 0 := hτ.measurable'.untopD 0
  have httm : Measurable fun ω => (((τ ω).untopD 0 : ℝ≥0) : ℝ) :=
    measurable_coe_nnreal_real.comp hτm
  set Eτ : Ω → ℝ := fun ω => EE m S q ((τ ω).untopD 0) ω with hEτ_def
  have hEτm : Measurable Eτ := (EE_jm m hR q).comp (hτm.prodMk measurable_id)
  have hEτi : Integrable Eτ P := (hN.integrable T).congr (Eventually.of_forall hNT)
  have hEτpos : ∀ ω, 0 < Eτ ω := fun ω => EE_pos m (S := S) q _ ω
  -- the means of the exponential martingale
  have hEmean : ∀ t, ∫ ω, EE m S q t ω ∂P = 1 := by
    intro t
    have := hE.setIntegral_eq (zero_le : (0:ℝ≥0) ≤ t) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at this
    rw [← this]
    simp [EE_zero m hS q]
  -- the double integrand
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T) with hν
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioc])
  set F : Ω × ℝ → ℝ := fun p => if p.2 < (((τ p.1).untopD 0 : ℝ≥0) : ℝ) then
      cc m q r (S.ε p.2.toNNReal p.1) * DD m S q r p.2.toNNReal p.1 *
        (EE m S q p.2.toNNReal p.1 - Eτ p.1) else 0 with hF_def
  have hpw : ∀ ω, Real.exp (-r * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) * Xbar m S 1 ((τ ω).untopD 0) ω ^ q +
      ∫ s in (0 : ℝ)..(((τ ω).untopD 0 : ℝ≥0) : ℝ),
        (r + q * m.δ - (q ^ 2 + q) / 2 * m.σ (S.ε s.toNNReal ω) ^ 2) *
          (Real.exp (-r * s) * Xbar m S 1 s.toNNReal ω ^ q)
      = Eτ ω + ∫ u, F (ω, u) ∂ν := fun ω => pw_main m hR q r ω _ T (htT ω)
  -- integrability of `F`
  have hEu_m : Measurable fun p : Ω × ℝ => EE m S q p.2.toNNReal p.1 :=
    (EE_jm m hR q).comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hEu : Integrable (fun p : Ω × ℝ => EE m S q p.2.toNNReal p.1) (P.prod ν) := by
    refine (integrable_prod_iff' hEu_m.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun u => (hE.integrable u.toNNReal : _), ?_⟩
    have : (fun u : ℝ => ∫ ω, ‖EE m S q u.toNNReal ω‖ ∂P) = fun _ => 1 := by
      funext u
      simp_rw [Real.norm_eq_abs, abs_of_pos (EE_pos m (S := S) q _ _)]
      exact hEmean _
    rw [this]; exact integrable_const _
  have hFm : Measurable F := by
    refine Measurable.ite (measurableSet_lt measurable_snd (httm.comp measurable_fst)) ?_
      measurable_const
    refine (((epsG_meas S hR.adapt hR.rc (cc m q r)).comp
      (measurable_snd.prodMk measurable_fst)).mul ?_).mul (hEu_m.sub (hEτm.comp measurable_fst))
    exact (DD_jm m hR q r).comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
      measurable_fst)
  have hFi : Integrable F (P.prod ν) := by
    refine Integrable.mono' ((hEu.add (hEτi.comp_fst ν)).const_mul (KD m q r T))
      hFm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simp only [hF_def]
    split_ifs with hp
    · rw [Real.norm_eq_abs, abs_mul]
      have hle : p.2.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2
        (le_of_lt (lt_of_lt_of_le hp (by exact_mod_cast htT p.1)))
      have h1 := ccD_le m hR q r T _ hle (S.ε p.2.toNNReal p.1) p.1
      have h2 : |EE m S q p.2.toNNReal p.1 - Eτ p.1| ≤ EE m S q p.2.toNNReal p.1 + Eτ p.1 := by
        have := EE_pos m (S := S) q p.2.toNNReal p.1
        have := hEτpos p.1
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul h1 h2 (abs_nonneg _) (KD_nonneg m q r T)
    · simp only [norm_zero]
      have := EE_pos m (S := S) q p.2.toNNReal p.1
      have := hEτpos p.1
      have := KD_nonneg m q r T
      exact mul_nonneg this (by simp only [Pi.add_apply]; linarith)
  -- indicator of the conditioning event
  set Aind : Ω → ℝ := A.indicator (fun _ => (1 : ℝ)) with hAind
  have hAindm : Measurable Aind := measurable_const.indicator hAm
  have hAF : Integrable (fun p : Ω × ℝ => Aind p.1 * F p) (P.prod ν) := by
    refine hFi.bdd_mul (c := 1) (hAindm.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    simp only [hAind, Set.indicator]
    split_ifs <;> simp
  -- each time slice integrates to zero
  have hslice : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, Aind ω * F (ω, u) ∂P = 0 := by
    intro u hu
    set t' := u.toNNReal with ht'_def
    have ht' : (t' : ℝ) = u := Real.coe_toNNReal u hu.1.le
    have ht'T : t' ≤ T := Real.toNNReal_le_iff_le_coe.2 hu.2
    set B := A ∩ {ω | u < (((τ ω).untopD 0 : ℝ≥0) : ℝ)} with hB_def
    have hset : {ω | u < (((τ ω).untopD 0 : ℝ≥0) : ℝ)} = {ω | τ ω ≤ (t' : WithTop ℝ≥0)}ᶜ := by
      ext ω
      simp only [mem_setOf_eq, mem_compl_iff]
      rw [key ω t', ← NNReal.coe_le_coe, ht', not_le]
    have hBm : MeasurableSet[S.ℱ t'] B := by
      refine (S.ℱ.mono (zero_le : (0:ℝ≥0) ≤ t') _ hAm0).inter ?_
      rw [hset]; exact (hτ t').compl
    have hSm : Measurable[S.ℱ t'] fun ω => sigSqInt m S t' ω := by
      have := @intStop_meas Ω (S.ℱ t') S.ε t'
        (fun t ht => (hR.adapt t).mono (S.ℱ.mono ht) le_rfl) hR.rc (fun i => m.σ i ^ 2)
      exact this
    have hDm : Measurable[S.ℱ t'] fun ω => DD m S q r t' ω := by
      unfold DD
      exact Measurable.exp (measurable_const.add (measurable_const.mul hSm))
    have hgm : Measurable[S.ℱ t'] fun ω => cc m q r (S.ε t' ω) * DD m S q r t' ω :=
      ((measurable_of_countable (cc m q r)).comp (hR.adapt t')).mul hDm
    set H : Ω → ℝ := B.indicator (fun ω => cc m q r (S.ε t' ω) * DD m S q r t' ω) with hH_def
    have hHm : StronglyMeasurable[S.ℱ t'] H := (hgm.indicator hBm).stronglyMeasurable
    have hHb : ∀ ω, ‖H ω‖ ≤ KD m q r T := by
      intro ω
      simp only [hH_def, Set.indicator]
      split_ifs
      · rw [Real.norm_eq_abs]; exact ccD_le m hR q r T t' ht'T _ ω
      · simp only [norm_zero]; exact KD_nonneg m q r T
    have hpt : ∀ ω, Aind ω * F (ω, u) = H ω * N t' ω - H ω * N T ω := by
      intro ω
      rw [hNT ω]
      by_cases hωA : ω ∈ A
      · by_cases hlt : u < (((τ ω).untopD 0 : ℝ≥0) : ℝ)
        · have hle : (t' : WithTop ℝ≥0) ≤ τ ω := by
            rw [key2 ω t', ← NNReal.coe_le_coe, ht']; exact hlt.le
          rw [hN_def, stoppedProcess_eq_of_le hle]
          have hωB : ω ∈ B := ⟨hωA, hlt⟩
          simp only [hAind, hH_def, hF_def, Set.indicator_of_mem hωA, Set.indicator_of_mem hωB,
            if_pos hlt]
          ring
        · have hωB : ω ∉ B := fun h => hlt h.2
          simp only [hAind, hH_def, hF_def, Set.indicator_of_notMem hωB, if_neg hlt]
          ring
      · have hωB : ω ∉ B := fun h => hωA h.1
        simp only [hAind, hH_def, Set.indicator_of_notMem hωA, Set.indicator_of_notMem hωB]
        ring
    rw [integral_congr_ae (Eventually.of_forall hpt)]
    have i1 : Integrable (fun ω => H ω * N t' ω) P :=
      (hN.integrable t').bdd_mul (hHm.mono (S.ℱ.le t')).aestronglyMeasurable
        (Eventually.of_forall hHb)
    have i2 : Integrable (fun ω => H ω * N T ω) P :=
      (hN.integrable T).bdd_mul (hHm.mono (S.ℱ.le t')).aestronglyMeasurable
        (Eventually.of_forall hHb)
    rw [integral_sub i1 i2, mart_pull hN ht'T hHm (KD m q r T) hHb, sub_self]
  -- assemble
  have hcond : ∀ g : Ω → ℝ, ∫ ω, g ω ∂(Pcond P S j) =
      (P A).toReal⁻¹ * ∫ ω, A.indicator g ω ∂P := by
    intro g
    unfold Pcond
    rw [ProbabilityTheory.cond, integral_smul_measure, integral_indicator hAm,
      ENNReal.toReal_inv, smul_eq_mul]
  rw [integral_congr_ae (Eventually.of_forall hpw), hcond]
  have hind : ∀ ω, A.indicator (fun ω => Eτ ω + ∫ u, F (ω, u) ∂ν) ω =
      A.indicator Eτ ω + ∫ u, Aind ω * F (ω, u) ∂ν := by
    intro ω
    by_cases hω : ω ∈ A
    · simp [hAind, hω]
    · simp [hAind, hω]
  rw [integral_congr_ae (Eventually.of_forall hind),
    integral_add (hEτi.indicator hAm) hAF.integral_prod_left]
  have hzero : ∫ ω, ∫ u, Aind ω * F (ω, u) ∂ν ∂P = 0 := by
    rw [integral_integral_swap (f := fun ω u => Aind ω * F (ω, u)) hAF]
    have : ∀ᵐ u ∂ν, ∫ ω, Aind ω * F (ω, u) ∂P = 0 :=
      (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hslice)
    rw [integral_congr_ae this, integral_zero]
  have hfirst : ∫ ω, A.indicator Eτ ω ∂P = P.real A := by
    rw [integral_indicator hAm]
    calc ∫ ω in A, Eτ ω ∂P = ∫ ω in A, N T ω ∂P :=
          setIntegral_congr_fun hAm (fun ω _ => (hNT ω).symm)
      _ = ∫ ω in A, N 0 ω ∂P := (hN.setIntegral_eq (zero_le : (0:ℝ≥0) ≤ T) hAm0).symm
      _ = ∫ ω in A, (1 : ℝ) ∂P := setIntegral_congr_fun hAm (fun ω _ => hN0 ω)
      _ = P.real A := by simp
  rw [hzero, hfirst, add_zero, measureReal_def]
  exact inv_mul_cancel₀ (ENNReal.toReal_pos hPA.ne' (measure_ne_top P A)).ne'

end DynMain

end MFIrrevDYN

open MFIrrev.Equilibrium in
theorem solution (m : Params)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (q r : ℝ) (j : Fin 2) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime S.ℱ τ)
    (T : ℝ≥0) (hτT : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) :
    ∫ ω, (Real.exp (-r * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) * Xbar m S 1 ((τ ω).untopD 0) ω ^ q +
      ∫ s in (0 : ℝ)..(((τ ω).untopD 0 : ℝ≥0) : ℝ),
        (r + q * m.δ - (q ^ 2 + q) / 2 * m.σ (S.ε s.toNNReal ω) ^ 2) *
          (Real.exp (-r * s) * Xbar m S 1 s.toNNReal ω ^ q)) ∂(Pcond P S j) = 1 := by
  haveI := hS.1
  have hE : Martingale (MFIrrevDYN.EE m S q) S.ℱ P := ito_exp_martingale m P S hS q
  have hR := MFIrrevDYN.reg_of m P S hS
  have hN := EthierKurtz.rightCont_martingale_stopped P S.ℱ (MFIrrevDYN.EE m S q) hE
    (fun ω t => (MFIrrevDYN.EE_cont m hR q ω).continuousWithinAt) τ hτ
  exact MFIrrevDYN.dyn_main m hS q r j τ hτ T hτT hE hN
