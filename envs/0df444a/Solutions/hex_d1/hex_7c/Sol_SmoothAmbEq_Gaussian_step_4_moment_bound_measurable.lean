-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.step_4_moment_bound_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:30:55.145279+00:00
-- url     : https://prove2.me/submissions/a51ac04d-8cc0-486a-8dc2-0bc9e4da2199

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate
import Theorems.hex_1c.hex_2a.Thm_SmoothAmbEq_Gaussian_ito_integral_unique
import Theorems.hex_7e.hex_b3.Thm_SmoothAmbEq_Gaussian_ito_integral_affine
import Theorems.hex_de.hex_45.Thm_SmoothAmbEq_Gaussian_lemma_5_3
import Theorems.hex_f1.hex_94.Thm_SmoothAmbEq_Gaussian_lemma_C_1
import Theorems.hex_45.hex_a1.Thm_SmoothAmbEq_Gaussian_proposition_5_4_bounds
import Definitions.hex_60.hex_fe.Def_SmoothAmbEq_Gaussian_Equilibrium
import Theorems.hex_ce.hex_45.Thm_SmoothAmbEq_Gaussian_lemma_C_2


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Interval

namespace PiI

open SmoothAmbEq.Gaussian


/-! ## General tools -/

section Tools

/-- Left-endpoint Riemann sums of a continuous function converge to its integral. -/
lemma riemann (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1),
      (b - a) / (n + 1) * f (a + i * ((b - a) / (n + 1)))) atTop (𝓝 (∫ x in a..b, f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hba : 0 < b - a := by linarith
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδf⟩ := huc (ε / (2 * (b - a))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N, fun n hn => ?_⟩
  set k := (b - a) / (n + 1) with hk
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hk0 : 0 < k := by positivity
  have hkδ : k < δ := by
    rw [hk, div_lt_iff₀ hn1]
    rw [div_lt_iff₀ hδ] at hN
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  set x : ℕ → ℝ := fun i => a + i * k with hx
  have hxmem : ∀ i, i ≤ n + 1 → x i ∈ Icc a b := by
    intro i hi
    have hi' : (i : ℝ) ≤ n + 1 := by exact_mod_cast hi
    constructor
    · simp only [hx]; have : (0:ℝ) ≤ i * k := by positivity
      linarith
    · simp only [hx]
      have : (i : ℝ) * k ≤ (n + 1) * k := mul_le_mul_of_nonneg_right hi' hk0.le
      have h2 : (n + 1 : ℝ) * k = b - a := by rw [hk]; field_simp
      linarith
  have hxsucc : ∀ i : ℕ, x (i + 1) = x i + k := by
    intro i; simp only [hx]; push_cast; ring
  have hxlast : x (n + 1) = b := by
    simp only [hx]; push_cast; rw [hk]; field_simp; ring
  have hsub : ∀ i, i < n + 1 → uIcc (x i) (x (i + 1)) ⊆ Icc a b := by
    intro i hi
    rw [uIcc_of_le (by rw [hxsucc]; linarith)]
    exact Icc_subset_Icc (hxmem i hi.le).1 (hxmem (i + 1) hi).2
  have hint : ∀ i < n + 1, IntervalIntegrable f MeasureTheory.volume (x i) (x (i + 1)) :=
    fun i hi => (hf.mono (hsub i hi)).intervalIntegrable
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have hx0 : x 0 = a := by simp [hx]
  rw [hx0, hxlast] at hsum
  rw [← hsum, dist_eq_norm, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      ‖k * f (a + i * k) - ∫ u in x i..x (i + 1), f u‖ ≤ ε / (2 * (b - a)) * k := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hconst : k * f (a + i * k) = ∫ _ in x i..x (i + 1), f (x i) := by
      rw [intervalIntegral.integral_const, hxsucc]; simp [hx, smul_eq_mul]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint i hi)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x i) (b := x (i + 1))
      (C := ε / (2 * (b - a))) (f := fun u => f (x i) - f u) ?_
    · rw [hxsucc, add_sub_cancel_left, abs_of_pos hk0] at this
      rw [hxsucc]; exact this
    · intro u hu
      rw [uIoc_of_le (by rw [hxsucc]; linarith)] at hu
      rw [hxsucc] at hu
      have hu' : u ∈ Icc a b := hsub i hi (by
        rw [uIcc_of_le (by rw [hxsucc]; linarith), hxsucc]; exact ⟨hu.1.le, hu.2⟩)
      have := hδf (x i) (hxmem i hi.le) u hu' (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
      rw [Real.dist_eq] at this
      exact this.le
  calc ‖∑ i ∈ Finset.range (n + 1), (k * f (a + i * k) - ∫ u in x i..x (i + 1), f u)‖
      ≤ ∑ i ∈ Finset.range (n + 1), ‖k * f (a + i * k) - ∫ u in x i..x (i + 1), f u‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), ε / (2 * (b - a)) * k := Finset.sum_le_sum hterm
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hk]; push_cast; field_simp
    _ < ε := by linarith

/-- An a.e. limit of a.e.-strongly measurable functions (w.r.t. a sub-σ-algebra `m`, not
necessarily contained in the ambient one) is a.e.-strongly measurable w.r.t. `m`. -/
lemma aesm_lim {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω) (P : @Measure Ω mΩ)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (hf : ∀ n, AEStronglyMeasurable[m] (f n) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    AEStronglyMeasurable[m] g P := by
  classical
  set G : ℕ → Ω → ℝ := fun n => (hf n).mk (f n) with hG
  have hGm : ∀ n, Measurable[m] (G n) := fun n => (hf n).stronglyMeasurable_mk.measurable
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => G n ω) atTop (𝓝 (g ω)) := by
    have : ∀ᵐ ω ∂P, ∀ n, f n ω = G n ω := ae_all_iff.2 fun n => (hf n).ae_eq_mk
    filter_upwards [this, hlim] with ω h1 h2
    have : (fun n => G n ω) = fun n => f n ω := funext fun n => (h1 n).symm
    rw [this]; exact h2
  set S : Set Ω := {ω | ∃ l, Tendsto (fun n => G n ω) atTop (𝓝 l)} with hSdef
  have hS : MeasurableSet[m] S := measurableSet_exists_tendsto hGm
  set L : Ω → ℝ := fun ω => if ω ∈ S then limUnder atTop (fun n => G n ω) else 0 with hLdef
  set H : ℕ → Ω → ℝ := fun n ω => if ω ∈ S then G n ω else 0 with hHdef
  have hHm : ∀ n, Measurable[m] (H n) := fun n => Measurable.ite hS (hGm n) measurable_const
  have hHL : Tendsto H atTop (𝓝 L) := by
    rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ S
    · simp only [hHdef, hLdef, if_pos hω]
      exact tendsto_nhds_limUnder hω
    · simp only [hHdef, hLdef, if_neg hω]
      exact tendsto_const_nhds
  have hL : Measurable[m] L := measurable_of_tendsto_metrizable hHm hHL
  refine ⟨L, hL.stronglyMeasurable, ?_⟩
  filter_upwards [hae] with ω hω
  have hω' : ω ∈ S := ⟨_, hω⟩
  simp only [hLdef, if_pos hω']
  exact tendsto_nhds_unique hω (tendsto_nhds_limUnder hω')

lemma aesm_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω) (P : @Measure Ω mΩ)
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, AEStronglyMeasurable[m] (f i) P) :
    AEStronglyMeasurable[m] (fun ω => ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact aestronglyMeasurable_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Time integrals of a.e.-continuous processes are measurable w.r.t. any σ-algebra to which
the process is adapted (Riemann sums). -/
lemma integral_aesm {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω) (P : @Measure Ω mΩ)
    (F : ℝ → Ω → ℝ) {c d : ℝ} (hcd : c ≤ d)
    (hF : ∀ u ∈ Icc c d, AEStronglyMeasurable[m] (F u) P)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun u => F u ω) (Icc c d)) :
    AEStronglyMeasurable[m] (fun ω => ∫ u in c..d, F u ω) P := by
  rcases hcd.eq_or_lt with h | h
  · subst h
    simp only [intervalIntegral.integral_same]
    exact aestronglyMeasurable_const
  refine aesm_lim m P (fun (n : ℕ) ω => ∑ i ∈ Finset.range (n + 1),
      (d - c) / (n + 1) * F (c + i * ((d - c) / (n + 1))) ω) _ (fun n => ?_) ?_
  · refine aesm_sum m P _ (fun (i : ℕ) ω => (d - c) / (n + 1) * F (c + i * ((d - c) / (n + 1))) ω)
      fun i hi => ?_
    refine (hF _ ⟨?_, ?_⟩).const_mul _
    · have : (0 : ℝ) ≤ i * ((d - c) / (n + 1)) := by
        have : 0 ≤ d - c := by linarith
        positivity
      linarith
    · have hi' : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hn : (0 : ℝ) < n + 1 := by positivity
      have : (i : ℝ) * ((d - c) / (n + 1)) ≤ d - c := by
        rw [mul_div_assoc', div_le_iff₀ hn]
        nlinarith
      linarith
  · filter_upwards [hcont] with ω hω
    exact riemann (fun u => F u ω) h hω


variable {Ω : Type*} [MeasurableSpace Ω]

lemma filt_mono (W : ℝ≥0 → Ω → ℝ) (t : ℝ) {v w : ℝ≥0} (h : v ≤ w) :
    shiftFiltration W t v ≤ shiftFiltration W t w := by
  unfold shiftFiltration
  exact iSup₂_le fun u hu => le_iSup₂ (f := fun u (_ : u ≤ w) =>
    MeasurableSpace.comap (shiftBM W t u) (by infer_instance)) u (hu.trans h)

lemma shiftBM_meas (W : ℝ≥0 → Ω → ℝ) (t : ℝ) {u v : ℝ≥0} (h : u ≤ v) :
    Measurable[shiftFiltration W t v] (shiftBM W t u) := by
  apply Measurable.of_comap_le
  unfold shiftFiltration
  exact le_iSup₂ (f := fun u (_ : u ≤ v) =>
    MeasurableSpace.comap (shiftBM W t u) (by infer_instance)) u h


end Tools

lemma ftc_right {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u => ∫ s in a..u, f s) (f t) (Icc a b) t := by
  set g : ℝ → ℝ := fun s => f (max a (min s b)) with hg_def
  have hgc : Continuous g := by
    apply hf.comp_continuous (by fun_prop)
    intro s; exact ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hgf : EqOn g f (Icc a b) := by
    intro s hs; simp [hg_def, min_eq_left hs.2, max_eq_right hs.1]
  have hd : HasDerivAt (fun u => ∫ s in a..u, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  rw [← hgf ht]
  refine hd.hasDerivWithinAt.congr_of_mem ?_ ht
  intro u hu
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hu.1] at hs
  exact (hgf ⟨hs.1, hs.2.trans hu.2⟩).symm

/-- Uniqueness for the linear integral equation `f(s) = x₀ + ∫_{t₀}^s r f`. -/

lemma lin_unique {f : ℝ → ℝ} {t₀ T x₀ r : ℝ} (hT : t₀ ≤ T) (hf : ContinuousOn f (Icc t₀ T))
    (h : ∀ s ∈ Icc t₀ T, f s = x₀ + ∫ u in t₀..s, r * f u) :
    ∀ s ∈ Icc t₀ T, f s = x₀ * Real.exp (r * (s - t₀)) := by
  set F : ℝ → ℝ := fun s => ∫ u in t₀..s, f u with hF
  have hFd : ∀ s ∈ Icc t₀ T, HasDerivWithinAt F (f s) (Icc t₀ T) s :=
    fun s hs => ftc_right hT hf hs
  have hFeq : ∀ s ∈ Icc t₀ T, f s = x₀ + r * F s := by
    intro s hs
    rw [h s hs, hF, intervalIntegral.integral_const_mul]
  set K : ℝ → ℝ := fun s => Real.exp (-(r * (s - t₀))) * (x₀ + r * F s) with hK
  have hKd : ∀ s ∈ Icc t₀ T, HasDerivWithinAt K 0 (Icc t₀ T) s := by
    intro s hs
    have he : HasDerivAt (fun s => Real.exp (-(r * (s - t₀))))
        (Real.exp (-(r * (s - t₀))) * (-(r * 1))) s := by
      have := ((((hasDerivAt_id' s).sub_const t₀).const_mul r).neg).exp
      simpa using this
    have := he.hasDerivWithinAt.mul (((hFd s hs).const_mul r).const_add x₀)
    refine this.congr_deriv ?_
    rw [hFeq s hs]; ring
  have hKc : ContinuousOn K (Icc t₀ T) := fun s hs => (hKd s hs).continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hKc (fun x hx =>
    (hKd x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1)))
  intro s hs
  have h1 := hconst s hs
  have hK0 : K t₀ = x₀ := by simp [hK, hF]
  rw [hK0] at h1
  simp only [hK] at h1
  rw [hFeq s hs]
  have hpos := Real.exp_pos (r * (s - t₀))
  have : Real.exp (-(r * (s - t₀))) * Real.exp (r * (s - t₀)) = 1 := by
    rw [← Real.exp_add]; simp
  calc x₀ + r * F s = Real.exp (r * (s - t₀)) *
        (Real.exp (-(r * (s - t₀))) * (x₀ + r * F s)) := by
          rw [← mul_assoc, mul_comm (Real.exp _) (Real.exp _), this, one_mul]
    _ = x₀ * Real.exp (r * (s - t₀)) := by rw [h1]; ring



/-! ## C¹ functions on a closed interval -/

/-- `g` is `C¹` on `[a, b]` (one-sided derivatives at the endpoints). -/
def C1On (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ g' : ℝ → ℝ, ContinuousOn g' (Icc a b) ∧ ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s

lemma C1On.cont {g : ℝ → ℝ} {a b : ℝ} (h : C1On g a b) : ContinuousOn g (Icc a b) := by
  obtain ⟨g', -, hd⟩ := h
  exact fun s hs => (hd s hs).continuousWithinAt

lemma c1_const (c a b : ℝ) : C1On (fun _ => c) a b :=
  ⟨fun _ => 0, continuousOn_const, fun _ _ => hasDerivWithinAt_const _ _ _⟩

lemma c1_id (a b : ℝ) : C1On (fun s => s) a b :=
  ⟨fun _ => 1, continuousOn_const, fun s _ => hasDerivWithinAt_id _ _⟩

lemma c1_add {f g : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) (hg : C1On g a b) :
    C1On (fun s => f s + g s) a b := by
  obtain ⟨f', hf'c, hf'⟩ := hf
  obtain ⟨g', hg'c, hg'⟩ := hg
  exact ⟨fun s => f' s + g' s, hf'c.add hg'c, fun s hs => (hf' s hs).add (hg' s hs)⟩

lemma c1_sub {f g : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) (hg : C1On g a b) :
    C1On (fun s => f s - g s) a b := by
  obtain ⟨f', hf'c, hf'⟩ := hf
  obtain ⟨g', hg'c, hg'⟩ := hg
  exact ⟨fun s => f' s - g' s, hf'c.sub hg'c, fun s hs => (hf' s hs).sub (hg' s hs)⟩

lemma c1_mul {f g : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) (hg : C1On g a b) :
    C1On (fun s => f s * g s) a b := by
  have hfc := hf.cont
  have hgc := hg.cont
  obtain ⟨f', hf'c, hf'⟩ := hf
  obtain ⟨g', hg'c, hg'⟩ := hg
  exact ⟨fun s => f' s * g s + f s * g' s, (hf'c.mul hgc).add (hfc.mul hg'c),
    fun s hs => (hf' s hs).mul (hg' s hs)⟩

lemma c1_inv {f : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) (h0 : ∀ s ∈ Icc a b, f s ≠ 0) :
    C1On (fun s => (f s)⁻¹) a b := by
  have hfc := hf.cont
  obtain ⟨f', hf'c, hf'⟩ := hf
  exact ⟨fun s => -f' s / f s ^ 2,
    hf'c.neg.div (hfc.pow 2) (fun s hs => pow_ne_zero 2 (h0 s hs)),
    fun s hs => (hf' s hs).inv (h0 s hs)⟩

lemma c1_div {f g : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) (hg : C1On g a b)
    (h0 : ∀ s ∈ Icc a b, g s ≠ 0) : C1On (fun s => f s / g s) a b := by
  simp only [div_eq_mul_inv]
  exact c1_mul hf (c1_inv hg h0)

lemma c1_exp {f : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) : C1On (fun s => Real.exp (f s)) a b := by
  have hfc := hf.cont
  obtain ⟨f', hf'c, hf'⟩ := hf
  exact ⟨fun s => Real.exp (f s) * f' s,
    (Real.continuous_exp.comp_continuousOn hfc).mul hf'c, fun s hs => (hf' s hs).exp⟩

lemma c1_shift {g : ℝ → ℝ} {a b : ℝ} (hg : C1On g a b) (t a' b' : ℝ) (h1 : a ≤ t + a')
    (h2 : t + b' ≤ b) : C1On (fun v => g (t + v)) a' b' := by
  obtain ⟨g', hg'c, hg'⟩ := hg
  have hmap : MapsTo (fun v => t + v) (Icc a' b') (Icc a b) :=
    fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  refine ⟨fun v => g' (t + v), hg'c.comp (continuousOn_const.add continuousOn_id) hmap,
    fun v hv => ?_⟩
  have := (hg' (t + v) (hmap hv)).comp v ((hasDerivWithinAt_id v (Icc a' b')).const_add t) hmap
  rw [mul_one] at this
  exact this

lemma ftc_icc {g g' : ℝ → ℝ} {a b : ℝ} (hg'c : ContinuousOn g' (Icc a b))
    (hg' : ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s) {u : ℝ} (hu : u ∈ Icc a b) :
    ∫ w in a..u, g' w = g u - g a := by
  have hcont : ContinuousOn g (Icc a b) := fun s hs => (hg' s hs).continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu.1
    (hcont.mono (Icc_subset_Icc le_rfl hu.2))
  · intro x hx
    have hx' : x ∈ Ioo a b := ⟨hx.1, hx.2.trans_le hu.2⟩
    exact ((hg' x (Ioo_subset_Icc_self hx')).hasDerivAt (Icc_mem_nhds hx'.1 hx'.2)).hasDerivWithinAt
  · exact (hg'c.mono (by rw [uIcc_of_le hu.1]; exact Icc_subset_Icc le_rfl hu.2)).intervalIntegrable

/-- A `C¹` function on `[a, b]` extends to a globally `C¹` function. -/
lemma c1_extend {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : C1On g a b) :
    ∃ p p' : ℝ → ℝ, (∀ u, HasDerivAt p (p' u) u) ∧ Continuous p' ∧ EqOn p g (Icc a b) := by
  obtain ⟨g', hg'c, hg'⟩ := hg
  set cl : ℝ → ℝ := fun u => max a (min u b) with hcl
  have hclc : Continuous cl := by fun_prop
  have hclm : ∀ u, cl u ∈ Icc a b := fun u => ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hcli : ∀ u ∈ Icc a b, cl u = u := fun u hu => by
    simp [hcl, min_eq_left hu.2, max_eq_right hu.1]
  have hk : Continuous fun u => g' (cl u) :=
    hg'c.comp_continuous hclc hclm
  refine ⟨fun u => g a + ∫ w in a..u, g' (cl w), fun u => g' (cl u), fun u => ?_, hk, ?_⟩
  · exact (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _)
      (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt).const_add _
  · intro u hu
    simp only
    have : ∫ w in a..u, g' (cl w) = ∫ w in a..u, g' w := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [uIcc_of_le hu.1] at hw
      simp only [hcli w ⟨hw.1, hw.2.trans hu.2⟩]
    rw [this, ftc_icc hg'c hg' hu]
    ring

/-! ## The coefficients of `π*` are `C¹` -/

section Coef

variable (M : Model) (c : Coeffs)

lemma zeta_pos {s : ℝ} (hs : 0 ≤ s) : 0 < M.ζ s := by
  have h1 := M.hσ
  have h2 := M.hσ₀
  have : 0 < M.σ ^ 2 + s * M.σ₀ ^ 2 :=
    add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hs (sq_nonneg _))
  unfold Model.ζ
  positivity

lemma c1_zeta : C1On M.ζ 0 M.T := by
  have h : C1On (fun s => M.σ ^ 2 * M.σ₀ ^ 2 / (M.σ ^ 2 + s * M.σ₀ ^ 2)) 0 M.T :=
    c1_div (c1_const _ _ _) (c1_add (c1_const _ _ _) (c1_mul (c1_id _ _) (c1_const _ _ _)))
      (fun s hs => (add_pos_of_pos_of_nonneg (by have := M.hσ; positivity)
        (mul_nonneg hs.1 (sq_nonneg _))).ne')
  exact h

lemma c1_zinv : C1On (fun s => (M.ζ s)⁻¹) 0 M.T :=
  c1_inv (c1_zeta M) (fun _ hs => (zeta_pos M hs.1).ne')

variable {M c}

lemma m_cont (hc : SolvesODE510 M c) : ContinuousOn c.m₁ (Icc 0 M.T) ∧
    ContinuousOn c.m₂ (Icc 0 M.T) ∧ ContinuousOn c.m₃ (Icc 0 M.T) :=
  ⟨fun s hs => (hc.2.1 s hs).continuousWithinAt, fun s hs => (hc.2.2.1 s hs).continuousWithinAt,
    fun s hs => (hc.2.2.2.1 s hs).continuousWithinAt⟩

lemma a1_cont (hc : SolvesODE510 M c) :
    ContinuousOn (fun s => a₁ M s (c.m₂ s) (c.m₃ s)) (Icc 0 M.T) := by
  obtain ⟨-, h2, h3⟩ := m_cont hc
  have hz := (c1_zeta M).cont
  have hzi := (c1_zinv M).cont
  show ContinuousOn (fun s => (1 + M.ζ s * c.m₂ s) * ((M.ζ s)⁻¹ + M.α * c.m₂ s) /
    ((M.ζ s)⁻¹ - M.α * c.m₃ s)) _
  exact ((continuousOn_const.add (hz.mul h2)).mul (hzi.add (continuousOn_const.mul h2))).div
    (hzi.sub (continuousOn_const.mul h3)) (fun s hs => (hc.1 s hs).ne')

lemma c1_m2 (hc : SolvesODE510 M c) : C1On c.m₂ 0 M.T := by
  obtain ⟨-, h2, -⟩ := m_cont hc
  have hz := (c1_zeta M).cont
  exact ⟨_, ((((continuousOn_const.add (hz.mul h2)).mul (a1_cont hc)).add (hz.mul h2)).div_const _),
    hc.2.2.1⟩

lemma c1_m3 (hc : SolvesODE510 M c) : C1On c.m₃ 0 M.T := by
  obtain ⟨-, h2, -⟩ := m_cont hc
  have hz := (c1_zeta M).cont
  exact ⟨_, (((continuousOn_const.mul hz).mul h2).sub ((hz.pow 2).mul (h2.pow 2))).div_const _,
    hc.2.2.2.1⟩

lemma c1_m1 (hc : SolvesODE510 M c) : C1On c.m₁ 0 M.T := by
  obtain ⟨h1, -, -⟩ := m_cont hc
  have hz := (c1_zeta M).cont
  exact ⟨_, (((continuousOn_const.mul hz).mul h1).sub ((a1_cont hc).pow 2)).div_const _,
    hc.2.1⟩

lemma c1_a1 (hc : SolvesODE510 M c) : C1On (fun s => a₁ M s (c.m₂ s) (c.m₃ s)) 0 M.T := by
  have h : C1On (fun s => (1 + M.ζ s * c.m₂ s) * ((M.ζ s)⁻¹ + M.α * c.m₂ s) /
      ((M.ζ s)⁻¹ - M.α * c.m₃ s)) 0 M.T :=
    c1_div (c1_mul (c1_add (c1_const _ _ _) (c1_mul (c1_zeta M) (c1_m2 hc)))
      (c1_add (c1_zinv M) (c1_mul (c1_const _ _ _) (c1_m2 hc))))
      (c1_sub (c1_zinv M) (c1_mul (c1_const _ _ _) (c1_m3 hc))) (fun s hs => (hc.1 s hs).ne')
  exact h

variable (M c)

/-- the feedback coefficient: `π*(s, x, b) = AA(s) (b - r)` -/
noncomputable def AA (s : ℝ) : ℝ :=
  Real.exp (-M.r * (M.T - s)) / (M.k * M.σ ^ 2) * (a₁ M s (c.m₂ s) (c.m₃ s) + M.ζ s * c.m₁ s)

lemma piStar_eq (s x b : ℝ) : piStar M c s x b = AA M c s * (b - M.r) := rfl

variable {M c}

lemma c1_AA (hc : SolvesODE510 M c) : C1On (AA M c) 0 M.T := by
  have hk : M.k * M.σ ^ 2 ≠ 0 := by have := M.hk; have := M.hσ; positivity
  have h : C1On (fun s => Real.exp (-M.r * (M.T - s)) / (M.k * M.σ ^ 2) *
      (a₁ M s (c.m₂ s) (c.m₃ s) + M.ζ s * c.m₁ s)) 0 M.T :=
    c1_mul (c1_div (c1_exp (c1_mul (c1_const _ _ _) (c1_sub (c1_const _ _ _) (c1_id _ _))))
      (c1_const _ _ _) (fun _ _ => hk)) (c1_add (c1_a1 hc) (c1_mul (c1_zeta M) (c1_m1 hc)))
  exact h

variable (M c)

/-- deterministic part of the diffusion integrand, in elapsed time -/
noncomputable def PP (t z β v : ℝ) : ℝ :=
  M.σ * (AA M c (t + v) * (M.ζ (t + v) * (β / M.ζ t + z * ((t + v) - t) / M.σ ^ 2) - M.r))

/-- coefficient of the Brownian increment in the diffusion integrand -/
noncomputable def QQ (t v : ℝ) : ℝ := AA M c (t + v) * M.ζ (t + v)

variable {M c}

lemma c1_PP (hc : SolvesODE510 M c) {t : ℝ} (ht : t ∈ Icc 0 M.T) (z β : ℝ) :
    C1On (PP M c t z β) 0 (M.T - t) := by
  have hA := c1_shift (c1_AA hc) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  have hZ := c1_shift (c1_zeta M) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  have hs : M.σ ^ 2 ≠ 0 := by have := M.hσ; positivity
  exact c1_mul (c1_const _ _ _) (c1_mul hA (c1_sub (c1_mul hZ (c1_add (c1_const _ _ _)
    (c1_div (c1_mul (c1_const _ _ _) (c1_sub (c1_add (c1_const _ _ _) (c1_id _ _))
      (c1_const _ _ _))) (c1_const _ _ _) (fun _ _ => hs)))) (c1_const _ _ _)))

lemma c1_QQ (hc : SolvesODE510 M c) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    C1On (QQ M c t) 0 (M.T - t) := by
  have hA := c1_shift (c1_AA hc) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  have hZ := c1_shift (c1_zeta M) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  exact c1_mul hA hZ

end Coef

/-! ## Paths -/

section Path

variable {Ω : Type*} [MeasurableSpace Ω]

lemma toNN_shift {t : ℝ} (ht : 0 ≤ t) (v : ℝ≥0) : (t + v).toNNReal = t.toNNReal + v := by
  ext
  simp [Real.coe_toNNReal _ (by positivity : 0 ≤ t + v), Real.coe_toNNReal _ ht]

lemma toNN_split {t w : ℝ} (ht : 0 ≤ t) (hw : t ≤ w) :
    w.toNNReal = t.toNNReal + (w - t).toNNReal := by
  ext
  simp [Real.coe_toNNReal _ ht, Real.coe_toNNReal _ (sub_nonneg.2 hw),
    Real.coe_toNNReal _ (ht.trans hw)]

lemma W_diff (W : ℝ≥0 → Ω → ℝ) {t w : ℝ} (ht : 0 ≤ t) (hw : t ≤ w) (ω : Ω) :
    W w.toNNReal ω - W t.toNNReal ω = shiftBM W t (w - t).toNNReal ω := by
  unfold shiftBM
  rw [← toNN_split ht hw]

variable (M : Model) (c : Coeffs)

lemma integrand_eq (W : ℝ≥0 → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) (z β x : ℝ) (v : ℝ≥0) (ω : Ω) :
    piStar M c (t + v) x (betaZ M W z t β (t + v) ω) * M.σ =
      PP M c t z β v + QQ M c t v * shiftBM W t v ω := by
  rw [piStar_eq]
  unfold betaZ PP QQ shiftBM
  rw [toNN_shift ht v]
  have := M.hσ.ne'
  field_simp
  ring

variable {M c}

lemma betaZ_cont (W : ℝ≥0 → Ω → ℝ) (z t β : ℝ) (ω : Ω) (hω : Continuous fun s => W s ω) :
    ContinuousOn (fun u => betaZ M W z t β u ω) (Icc 0 M.T) := by
  unfold betaZ
  have hW' : Continuous fun u : ℝ => W u.toNNReal ω := hω.comp continuous_real_toNNReal
  exact (c1_zeta M).cont.mul (Continuous.continuousOn (by fun_prop))

lemma pi_cont (hc : SolvesODE510 M c) (W : ℝ≥0 → Ω → ℝ) (z t β : ℝ) (ω : Ω)
    (hω : Continuous fun s => W s ω) :
    ContinuousOn (fun u => piStar M c u 0 (betaZ M W z t β u ω)) (Icc 0 M.T) := by
  show ContinuousOn (fun u => AA M c u * (betaZ M W z t β u ω - M.r)) _
  exact (c1_AA hc).cont.mul ((betaZ_cont W z t β ω hω).sub continuousOn_const)

lemma betaZ_meas (W : ℝ≥0 → Ω → ℝ) (z t β : ℝ) (ht : 0 ≤ t) {u : ℝ} (hu : t ≤ u)
    {w : ℝ≥0} (hw : (u - t).toNNReal ≤ w) :
    Measurable[shiftFiltration W t w] (fun ω => betaZ M W z t β u ω) := by
  unfold betaZ
  have h : (fun ω => W u.toNNReal ω - W t.toNNReal ω) = shiftBM W t (u - t).toNNReal :=
    funext fun ω => W_diff W ht hu ω
  have hm : Measurable[shiftFiltration W t w] (fun ω => W u.toNNReal ω - W t.toNNReal ω) := by
    rw [h]; exact shiftBM_meas W t hw
  exact measurable_const.mul ((measurable_const.add measurable_const).add (hm.div_const _))

end Path

/-! ## The explicit Itô integral -/

section JR

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The explicit Itô integral of `ito_integral_affine`, at real elapsed time `s'`. -/
noncomputable def JR (W : ℝ≥0 → Ω → ℝ) (t τ : ℝ) (p p' q q' : ℝ → ℝ) (s' : ℝ) (ω : Ω) : ℝ :=
  (p (min s' τ) * shiftBM W t (min s' τ).toNNReal ω +
      1 / 2 * q (min s' τ) * shiftBM W t (min s' τ).toNNReal ω ^ 2)
    - ((∫ u in (0 : ℝ)..min s' τ, p' u * shiftBM W t u.toNNReal ω) +
        1 / 2 * ∫ u in (0 : ℝ)..min s' τ, q' u * shiftBM W t u.toNNReal ω ^ 2)
    - 1 / 2 * ∫ u in (0 : ℝ)..min s' τ, q u

lemma bbf_cont (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) (hω : Continuous fun s => W s ω) :
    Continuous fun u : ℝ => shiftBM W t u.toNNReal ω := by
  unfold shiftBM
  exact (hω.comp (continuous_const.add continuous_real_toNNReal)).sub continuous_const

lemma JR_cont (W : ℝ≥0 → Ω → ℝ) (t τ : ℝ) (p p' q q' : ℝ → ℝ) (hp : Continuous p)
    (hp' : Continuous p') (hq : Continuous q) (hq' : Continuous q') (ω : Ω)
    (hω : Continuous fun s => W s ω) : Continuous fun s' => JR W t τ p p' q q' s' ω := by
  have hb := bbf_cont W t ω hω
  have hmin : Continuous fun s' : ℝ => min s' τ := continuous_id.min continuous_const
  have i1 : Continuous fun m => ∫ u in (0 : ℝ)..m, p' u * shiftBM W t u.toNNReal ω :=
    intervalIntegral.continuous_primitive (fun a b => (hp'.mul hb).intervalIntegrable a b) 0
  have i2 : Continuous fun m => ∫ u in (0 : ℝ)..m, q' u * shiftBM W t u.toNNReal ω ^ 2 :=
    intervalIntegral.continuous_primitive (fun a b => (hq'.mul (hb.pow 2)).intervalIntegrable a b) 0
  have i3 : Continuous fun m => ∫ u in (0 : ℝ)..m, q u :=
    intervalIntegral.continuous_primitive (fun a b => hq.intervalIntegrable a b) 0
  unfold JR
  exact (((hp.comp hmin).mul (hb.comp hmin)).add ((continuous_const.mul (hq.comp hmin)).mul
    ((hb.comp hmin).pow 2))).sub ((i1.comp hmin).add (continuous_const.mul (i2.comp hmin)))
    |>.sub (continuous_const.mul (i3.comp hmin))

lemma JR_aesm (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (t τ : ℝ)
    (hτ : 0 ≤ τ) (p p' q q' : ℝ → ℝ) (hp' : Continuous p') (hq' : Continuous q') {s' : ℝ}
    (hs' : 0 ≤ s') {w : ℝ≥0} (hw : s'.toNNReal ≤ w) :
    AEStronglyMeasurable[shiftFiltration W t w] (JR W t τ p p' q q' s') P := by
  set m := min s' τ with hm
  have hm0 : 0 ≤ m := le_min hs' hτ
  have hmw : ∀ u ∈ Icc 0 m, u.toNNReal ≤ w := fun u hu =>
    (Real.toNNReal_le_toNNReal (hu.2.trans (min_le_left _ _))).trans hw
  have hB : ∀ u ∈ Icc 0 m, Measurable[shiftFiltration W t w] (shiftBM W t u.toNNReal) :=
    fun u hu => shiftBM_meas W t (hmw u hu)
  have hBm := hB m ⟨hm0, le_rfl⟩
  have hc : ∀ᵐ ω ∂P, Continuous fun u : ℝ => shiftBM W t u.toNNReal ω := by
    filter_upwards [hW.cont] with ω hω
    exact bbf_cont W t ω hω
  have i1 : AEStronglyMeasurable[shiftFiltration W t w]
      (fun ω => ∫ u in (0 : ℝ)..m, p' u * shiftBM W t u.toNNReal ω) P := by
    refine integral_aesm (shiftFiltration W t w) P (fun u ω => p' u * shiftBM W t u.toNNReal ω) hm0
      (fun u hu => ((hB u hu).const_mul _).aestronglyMeasurable) ?_
    filter_upwards [hc] with ω hω
    exact (hp'.mul hω).continuousOn
  have i2 : AEStronglyMeasurable[shiftFiltration W t w]
      (fun ω => ∫ u in (0 : ℝ)..m, q' u * shiftBM W t u.toNNReal ω ^ 2) P := by
    refine integral_aesm (shiftFiltration W t w) P (fun u ω => q' u * shiftBM W t u.toNNReal ω ^ 2) hm0
      (fun u hu => (((hB u hu).pow_const 2).const_mul _).aestronglyMeasurable) ?_
    filter_upwards [hc] with ω hω
    exact (hq'.mul (hω.pow 2)).continuousOn
  have h0 : Measurable[shiftFiltration W t w] (fun ω => p m * shiftBM W t m.toNNReal ω +
      1 / 2 * q m * shiftBM W t m.toNNReal ω ^ 2) :=
    (hBm.const_mul _).add ((hBm.pow_const 2).const_mul _)
  unfold JR
  exact ((h0.aestronglyMeasurable.sub (i1.add (i2.const_mul _))).sub
    aestronglyMeasurable_const)

end JR

/-! ## The wealth process under `π*` -/

section Wealth

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `π*` along the posterior mean (it does not depend on wealth). -/
noncomputable def πp (M : Model) (c : Coeffs) (W : ℝ≥0 → Ω → ℝ) (t z β : ℝ) (u : ℝ)
    (ω : Ω) : ℝ :=
  piStar M c u 0 (betaZ M W z t β u ω)

/-- the forcing term `x + ∫ π*(z - r) + I` -/
noncomputable def GG (M : Model) (c : Coeffs) (W : ℝ≥0 → Ω → ℝ) (t z β x τ : ℝ)
    (p p' q q' : ℝ → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  x + (∫ u in t..s, πp M c W t z β u ω * (z - M.r)) + JR W t τ p p' q q' ((s - t).toNNReal : ℝ) ω

/-- `e^{rs} ∫_t^s e^{-ru} G_u du` -/
noncomputable def YY (M : Model) (c : Coeffs) (W : ℝ≥0 → Ω → ℝ) (t z β x τ : ℝ)
    (p p' q q' : ℝ → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  Real.exp (M.r * s) * ∫ u in t..s, Real.exp (-(M.r * u)) * GG M c W t z β x τ p p' q q' u ω

/-- the wealth `X = G + r Y` (variation of constants) -/
noncomputable def XX (M : Model) (c : Coeffs) (W : ℝ≥0 → Ω → ℝ) (t z β x τ : ℝ)
    (p p' q q' : ℝ → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  GG M c W t z β x τ p p' q q' s ω + M.r * YY M c W t z β x τ p p' q q' s ω

variable {M : Model} {c : Coeffs} {W : ℝ≥0 → Ω → ℝ} {t z β x τ : ℝ} {p p' q q' : ℝ → ℝ}

section Cont

variable (hc : SolvesODE510 M c) (ht : t ∈ Icc 0 M.T) (hp : Continuous p) (hp' : Continuous p')
  (hq : Continuous q) (hq' : Continuous q') {ω : Ω} (hω : Continuous fun s => W s ω)
include hc ht hp hp' hq hq' hω

lemma GG_cont : ContinuousOn (fun s => GG M c W t z β x τ p p' q q' s ω) (Icc t M.T) := by
  have h1 : ContinuousOn (fun u => πp M c W t z β u ω * (z - M.r)) (Icc t M.T) :=
    ((pi_cont hc W z t β ω hω).mono (Icc_subset_Icc ht.1 le_rfl)).mul continuousOn_const
  have h2 : ContinuousOn (fun s => ∫ u in t..s, πp M c W t z β u ω * (z - M.r)) (Icc t M.T) :=
    fun s hs => (ftc_right ht.2 h1 hs).continuousWithinAt
  have h3 : Continuous (fun s : ℝ => JR W t τ p p' q q' ((s - t).toNNReal : ℝ) ω) :=
    (JR_cont W t τ p p' q q' hp hp' hq hq' ω hω).comp
      (NNReal.continuous_coe.comp (continuous_real_toNNReal.comp
        (continuous_id.sub continuous_const)))
  exact (continuousOn_const.add h2).add h3.continuousOn

lemma YY_deriv : ∀ s ∈ Icc t M.T, HasDerivWithinAt (fun s => YY M c W t z β x τ p p' q q' s ω)
    (M.r * YY M c W t z β x τ p p' q q' s ω + GG M c W t z β x τ p p' q q' s ω) (Icc t M.T) s := by
  intro s hs
  have hG := GG_cont (z := z) (β := β) (x := x) (τ := τ) hc ht hp hp' hq hq' hω
  have hf : ContinuousOn (fun u => Real.exp (-(M.r * u)) * GG M c W t z β x τ p p' q q' u ω)
      (Icc t M.T) :=
    (Continuous.continuousOn (by fun_prop)).mul hG
  have h1 := ftc_right ht.2 hf hs
  have h2 : HasDerivAt (fun s => Real.exp (M.r * s)) (Real.exp (M.r * s) * M.r) s := by
    simpa using ((hasDerivAt_id s).const_mul M.r).exp
  have h3 := h2.hasDerivWithinAt.mul h1
  refine h3.congr_deriv ?_
  have : Real.exp (M.r * s) * Real.exp (-(M.r * s)) = 1 := by
    rw [← Real.exp_add]; simp
  unfold YY
  linear_combination (GG M c W t z β x τ p p' q q' s ω) * this

lemma YY_cont : ContinuousOn (fun s => YY M c W t z β x τ p p' q q' s ω) (Icc t M.T) :=
  fun s hs => (YY_deriv (z := z) (β := β) (x := x) (τ := τ) hc ht hp hp' hq hq' hω s hs).continuousWithinAt

lemma XX_cont : ContinuousOn (fun s => XX M c W t z β x τ p p' q q' s ω) (Icc t M.T) :=
  (GG_cont hc ht hp hp' hq hq' hω).add (continuousOn_const.mul (YY_cont hc ht hp hp' hq hq' hω))

/-- the wealth equation (5.2), pathwise -/
lemma XX_eq {s : ℝ} (hs : s ∈ Icc t M.T) :
    XX M c W t z β x τ p p' q q' s ω = x + (∫ u in t..s, (M.r * XX M c W t z β x τ p p' q q' u ω
      + piStar M c u (XX M c W t z β x τ p p' q q' u ω) (betaZ M W z t β u ω) * (z - M.r)))
      + JR W t τ p p' q q' ((s - t).toNNReal : ℝ) ω := by
  have hsub : uIcc t s ⊆ Icc t M.T := by
    rw [uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2
  have ii : ∀ f : ℝ → ℝ, ContinuousOn f (Icc t M.T) → IntervalIntegrable f volume t s :=
    fun f hf => (hf.mono hsub).intervalIntegrable
  have hG := GG_cont (z := z) (β := β) (x := x) (τ := τ) hc ht hp hp' hq hq' hω
  have hY := YY_cont (z := z) (β := β) (x := x) (τ := τ) hc ht hp hp' hq hq' hω
  have hX := XX_cont (z := z) (β := β) (x := x) (τ := τ) hc ht hp hp' hq hq' hω
  have hπ : ContinuousOn (fun u => πp M c W t z β u ω * (z - M.r)) (Icc t M.T) :=
    ((pi_cont hc W z t β ω hω).mono (Icc_subset_Icc ht.1 le_rfl)).mul continuousOn_const
  have hftc : ∫ u in t..s, (M.r * YY M c W t z β x τ p p' q q' u ω
      + GG M c W t z β x τ p p' q q' u ω) = YY M c W t z β x τ p p' q q' s ω
        - YY M c W t z β x τ p p' q q' t ω :=
    ftc_icc ((continuousOn_const.mul hY).add hG) (YY_deriv hc ht hp hp' hq hq' hω) hs
  have hYt : YY M c W t z β x τ p p' q q' t ω = 0 := by simp [YY]
  have e1 : ∫ u in t..s, (M.r * XX M c W t z β x τ p p' q q' u ω
      + piStar M c u (XX M c W t z β x τ p p' q q' u ω) (betaZ M W z t β u ω) * (z - M.r))
      = M.r * (∫ u in t..s, XX M c W t z β x τ p p' q q' u ω)
        + ∫ u in t..s, πp M c W t z β u ω * (z - M.r) := by
    show ∫ u in t..s, (M.r * XX M c W t z β x τ p p' q q' u ω + πp M c W t z β u ω * (z - M.r))
      = _
    rw [intervalIntegral.integral_add
      (ii (fun u => M.r * XX M c W t z β x τ p p' q q' u ω) (continuousOn_const.mul hX)) (ii _ hπ),
      intervalIntegral.integral_const_mul]
  have e2 : ∫ u in t..s, XX M c W t z β x τ p p' q q' u ω
      = (∫ u in t..s, GG M c W t z β x τ p p' q q' u ω)
        + M.r * ∫ u in t..s, YY M c W t z β x τ p p' q q' u ω := by
    unfold XX
    rw [intervalIntegral.integral_add (ii _ hG)
      (ii (fun u => M.r * YY M c W t z β x τ p p' q q' u ω) (continuousOn_const.mul hY)),
      intervalIntegral.integral_const_mul]
  have e3 : ∫ u in t..s, (M.r * YY M c W t z β x τ p p' q q' u ω
      + GG M c W t z β x τ p p' q q' u ω)
      = M.r * (∫ u in t..s, YY M c W t z β x τ p p' q q' u ω)
        + ∫ u in t..s, GG M c W t z β x τ p p' q q' u ω := by
    rw [intervalIntegral.integral_add
      (ii (fun u => M.r * YY M c W t z β x τ p p' q q' u ω) (continuousOn_const.mul hY)) (ii _ hG),
      intervalIntegral.integral_const_mul]
  rw [e1, e2]
  have hGs : GG M c W t z β x τ p p' q q' s ω = x + (∫ u in t..s, πp M c W t z β u ω * (z - M.r))
      + JR W t τ p p' q q' ((s - t).toNNReal : ℝ) ω := rfl
  rw [show XX M c W t z β x τ p p' q q' s ω = GG M c W t z β x τ p p' q q' s ω
      + M.r * YY M c W t z β x τ p p' q q' s ω from rfl, hGs]
  rw [e3, hYt, sub_zero] at hftc
  linear_combination (-M.r) * hftc

end Cont

section Adapted

variable (P : Measure Ω) [IsProbabilityMeasure P] (hW : IsBrownianReal W P)
  (hc : SolvesODE510 M c) (ht : t ∈ Icc 0 M.T) (hτ : 0 ≤ τ) (hp : Continuous p)
  (hp' : Continuous p') (hq : Continuous q) (hq' : Continuous q')
include hW hc ht hτ hp' hq'

lemma GG_aesm {s : ℝ} (hs : s ∈ Icc t M.T) {u : ℝ} (hu : u ∈ Icc t s) :
    AEStronglyMeasurable[shiftFiltration W t (s - t).toNNReal]
      (GG M c W t z β x τ p p' q q' u) P := by
  have hπm : ∀ w ∈ Icc t u, AEStronglyMeasurable[shiftFiltration W t (s - t).toNNReal]
      (fun ω => πp M c W t z β w ω * (z - M.r)) P := by
    intro w hw
    have hmeas := betaZ_meas (M := M) W z t β ht.1 hw.1 (w := (s - t).toNNReal)
      (Real.toNNReal_le_toNNReal (by linarith [hw.2, hu.2]))
    show AEStronglyMeasurable[shiftFiltration W t (s - t).toNNReal] (fun ω => AA M c w * (betaZ M W z t β w ω - M.r) * (z - M.r)) P
    exact ((measurable_const.mul (hmeas.sub measurable_const)).mul
      measurable_const).aestronglyMeasurable
  have hint := integral_aesm (shiftFiltration W t (s - t).toNNReal) P (fun w ω => πp M c W t z β w ω * (z - M.r)) hu.1 hπm (by
    filter_upwards [hW.cont] with ω hω
    exact ((pi_cont hc W z t β ω hω).mono (Icc_subset_Icc ht.1 (hu.2.trans hs.2))).mul
      continuousOn_const)
  have hJ := JR_aesm P W hW t τ hτ p p' q q' hp' hq' (s' := ((u - t).toNNReal : ℝ))
    (NNReal.coe_nonneg _) (w := (s - t).toNNReal)
    (by rw [Real.toNNReal_coe]; exact Real.toNNReal_le_toNNReal (by linarith [hu.2]))
  unfold GG
  exact (aestronglyMeasurable_const.add hint).add hJ

include hp hq in
lemma XX_aesm {s : ℝ} (hs : s ∈ Icc t M.T) :
    AEStronglyMeasurable[shiftFiltration W t (s - t).toNNReal]
      (XX M c W t z β x τ p p' q q' s) P := by
  have hY : AEStronglyMeasurable[shiftFiltration W t (s - t).toNNReal] (YY M c W t z β x τ p p' q q' s) P := by
    unfold YY
    refine AEStronglyMeasurable.const_mul ?_ _
    refine integral_aesm (shiftFiltration W t (s - t).toNNReal) P
      (fun u ω => Real.exp (-(M.r * u)) * GG M c W t z β x τ p p' q q' u ω) hs.1
      (fun u hu => (GG_aesm P hW hc ht hτ hp' hq' hs hu).const_mul _) ?_
    filter_upwards [hW.cont] with ω hω
    exact (Continuous.continuousOn (by fun_prop)).mul
      ((GG_cont hc ht hp hp' hq hq' hω).mono (Icc_subset_Icc le_rfl hs.2))
  exact (GG_aesm P hW hc ht hτ hp' hq' hs ⟨hs.1, le_rfl⟩).add (hY.const_mul _)

end Adapted

section Integrand

variable (hc : SolvesODE510 M c) (ht : t ∈ Icc 0 M.T)
include hc ht

lemma pi_ii {ω : Ω} (hω : Continuous fun s => W s ω) (X : ℝ → Ω → ℝ) :
    IntervalIntegrable (fun u => (piStar M c u (X u ω) (betaZ M W z t β u ω)) ^ 2) volume t M.T := by
  have h := ((pi_cont hc W z t β ω hω).mono (Icc_subset_Icc ht.1 le_rfl)).pow 2
  exact ContinuousOn.intervalIntegrable
    (u := fun u => (piStar M c u (X u ω) (betaZ M W z t β u ω)) ^ 2)
    (by rw [uIcc_of_le ht.2]; exact h)

lemma wI_eq {ω : Ω} (hω : Continuous fun s => W s ω) (X : ℝ → Ω → ℝ)
    (hpe : EqOn p (PP M c t z β) (Icc 0 (M.T - t))) (hqe : EqOn q (QQ M c t) (Icc 0 (M.T - t)))
    (w : ℝ≥0) : wealthIntegrand M W (piStar M c) z t β X w ω =
      if (w : ℝ) ≤ M.T - t then p w + q w * shiftBM W t w ω else 0 := by
  have hII := pi_ii (z := z) (β := β) hc ht hω X
  unfold wealthIntegrand
  by_cases hw : (w : ℝ) ≤ M.T - t
  · have hmem : (w : ℝ) ∈ Icc 0 (M.T - t) := ⟨w.2, hw⟩
    rw [if_pos ⟨by linarith, hII⟩, if_pos hw, integrand_eq M c W ht.1 z β _ w ω,
      ← hpe hmem, ← hqe hmem]
  · rw [if_neg (fun h => hw (by linarith [h.1])), if_neg hw]

omit hc in
lemma wI_sq_ii (X : ℝ → Ω → ℝ) (t' : ℝ≥0) (ω : Ω) :
    IntervalIntegrable (fun u : ℝ => wealthIntegrand M W (piStar M c) z t β X u.toNNReal ω ^ 2)
      volume 0 t'.val := by
  by_cases hII : IntervalIntegrable
      (fun u => (piStar M c u (X u ω) (betaZ M W z t β u ω)) ^ 2) volume t M.T
  · have hg : IntervalIntegrable (fun u => M.σ ^ 2 *
        (piStar M c (u + t) (X (u + t) ω) (betaZ M W z t β (u + t) ω)) ^ 2) volume 0 (M.T - t) := by
      have := (hII.comp_add_right t).const_mul (M.σ ^ 2)
      simpa using this
    have hgo := (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.2 ht.2)).1 hg
    have hind : IntegrableOn ((Iic (M.T - t)).indicator (fun u => M.σ ^ 2 *
        (piStar M c (u + t) (X (u + t) ω) (betaZ M W z t β (u + t) ω)) ^ 2)) (Ioc 0 t'.val) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iic]
      exact hgo.mono_set (fun u hu => ⟨hu.2.1, hu.1⟩)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t'.2]
    refine hind.congr_fun (fun u hu => ?_) measurableSet_Ioc
    have hu0 : ((u.toNNReal : ℝ)) = u := Real.coe_toNNReal _ hu.1.le
    unfold wealthIntegrand
    rw [hu0]
    by_cases h : u ≤ M.T - t
    · rw [indicator_of_mem (show u ∈ Iic (M.T - t) from h), if_pos ⟨by linarith, hII⟩,
        add_comm u t]
      ring
    · rw [indicator_of_notMem (show u ∉ Iic (M.T - t) from h),
        if_neg (fun h' => h (by linarith [h'.1]))]
      simp
  · have : (fun u : ℝ => wealthIntegrand M W (piStar M c) z t β X u.toNNReal ω ^ 2) =
        fun _ => 0 := by
      funext u
      unfold wealthIntegrand
      rw [if_neg (fun h => hII h.2)]
      simp
    rw [this]
    exact intervalIntegrable_const

end Integrand

end Wealth

section Main

variable {Ω : Type*} [MeasurableSpace Ω]

lemma extensions {M : Model} {c : Coeffs} (hc : SolvesODE510 M c) {t : ℝ} (ht : t ∈ Icc 0 M.T)
    (z β : ℝ) : ∃ p p' q q' : ℝ → ℝ, (∀ u, HasDerivAt p (p' u) u) ∧ Continuous p' ∧
      (∀ u, HasDerivAt q (q' u) u) ∧ Continuous q' ∧ EqOn p (PP M c t z β) (Icc 0 (M.T - t)) ∧
      EqOn q (QQ M c t) (Icc 0 (M.T - t)) := by
  obtain ⟨p, p', hp, hp', hpe⟩ := c1_extend (sub_nonneg.2 ht.2) (c1_PP hc ht z β)
  obtain ⟨q, q', hq, hq', hqe⟩ := c1_extend (sub_nonneg.2 ht.2) (c1_QQ hc ht)
  exact ⟨p, p', q, q', hp, hp', hq, hq', hpe, hqe⟩

theorem XX_inside (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 M.T) (x β : ℝ) (p p' q q' : ℝ → ℝ) (hp : ∀ u, HasDerivAt p (p' u) u)
    (hp' : Continuous p') (hq : ∀ u, HasDerivAt q (q' u) u) (hq' : Continuous q')
    (hpe : EqOn p (PP M c t z β) (Icc 0 (M.T - t))) (hqe : EqOn q (QQ M c t) (Icc 0 (M.T - t))) :
    IsInsideWealth M P W (piStar M c) z t x β (XX M c W t z β x (M.T - t) p p' q q') := by
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun u => (hp u).continuousAt
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun u => (hq u).continuousAt
  have hτ : 0 ≤ M.T - t := sub_nonneg.2 ht.2
  refine ⟨fun s hs => XX_aesm P hW hc ht hτ hpc hp' hqc hq' hs,
    ?_, ?_, fun v ω => JR W t (M.T - t) p p' q q' (v : ℝ) ω, ?_, ?_⟩
  · filter_upwards [hW.cont] with ω hω
    exact XX_cont hc ht hpc hp' hqc hq' hω
  · filter_upwards [hW.cont] with ω hω
    exact pi_ii hc ht hω _
  · exact SmoothAmbEq.Gaussian.ito_integral_affine P W hW t (M.T - t) hτ p p' q q' hp hq hp' hq'
      _ (fun t' ω => wI_sq_ii ht _ t' ω)
      (by filter_upwards [hW.cont] with ω hω; exact wI_eq hc ht hω _ hpe hqe)
  · intro s hs
    filter_upwards [hW.cont] with ω hω
    exact XX_eq hc ht hpc hp' hqc hq' hω hs

theorem pi_exists (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 M.T) (x β : ℝ) : ∃ X, IsInsideWealth M P W (piStar M c) z t x β X := by
  obtain ⟨p, p', q, q', hp, hp', hq, hq', hpe, hqe⟩ := extensions hc ht z β
  exact ⟨_, XX_inside M c hc P W hW z ht x β p p' q q' hp hp' hq hq' hpe hqe⟩

theorem pi_unique (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 M.T) (x β : ℝ) (X Y : ℝ → Ω → ℝ)
    (hX : IsInsideWealth M P W (piStar M c) z t x β X)
    (hY : IsInsideWealth M P W (piStar M c) z t x β Y) :
    ∀ᵐ ω ∂P, ∀ s ∈ Icc t M.T, X s ω = Y s ω := by
  obtain ⟨-, hXc, -, IX, hIX, hXeq⟩ := hX
  obtain ⟨-, hYc, -, IY, hIY, hYeq⟩ := hY
  obtain ⟨p, p', q, q', hp, hp', hq, hq', hpe, hqe⟩ := extensions hc ht z β
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun u => (hp u).continuousAt
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun u => (hq u).continuousAt
  have hHeq : wealthIntegrand M W (piStar M c) z t β Y =
      wealthIntegrand M W (piStar M c) z t β X := rfl
  rw [hHeq] at hIY
  have hHm : ∀ᵐ ω ∂P, AEStronglyMeasurable
      (fun u : ℝ => wealthIntegrand M W (piStar M c) z t β X u.toNNReal ω) volume := by
    filter_upwards [hW.cont] with ω hω
    have h := wI_eq hc ht hω X hpe hqe
    have : (fun u : ℝ => wealthIntegrand M W (piStar M c) z t β X u.toNNReal ω) =
        fun u => if ((u.toNNReal : ℝ)) ≤ M.T - t then
          p u.toNNReal + q u.toNNReal * shiftBM W t u.toNNReal ω else 0 :=
      funext fun u => h u.toNNReal
    rw [this]
    have hb := bbf_cont W t ω hω
    have hcoe : Continuous fun u : ℝ => ((u.toNNReal : ℝ)) :=
      NNReal.continuous_coe.comp continuous_real_toNNReal
    exact (Measurable.ite (measurableSet_le hcoe.measurable measurable_const)
      ((hpc.comp hcoe).add ((hqc.comp hcoe).mul hb)).measurable
      measurable_const).aestronglyMeasurable
  have hI : ∀ v, IX v =ᵐ[P] IY v := fun v =>
    SmoothAmbEq.Gaussian.ito_integral_unique P W hW t _ IX IY hHm hIX hIY v
  have hT : t ≤ M.T := ht.2
  set D : Set ℝ := insert t (Ioo t M.T ∩ Set.range (Rat.cast : ℚ → ℝ)) with hD
  have hDc : D.Countable :=
    ((Set.countable_range _).mono Set.inter_subset_right).insert t
  have hDsub : D ⊆ Icc t M.T := by
    intro s hs
    rcases hs with rfl | ⟨hs, -⟩
    · exact ⟨le_rfl, hT⟩
    · exact ⟨hs.1.le, hs.2.le⟩
  have hclos : Icc t M.T ⊆ closure D := by
    by_cases h : t < M.T
    · have h1 : Ioo t M.T ⊆ closure (Ioo t M.T ∩ Set.range (Rat.cast : ℚ → ℝ)) :=
        Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
      rw [← closure_Ioo h.ne]
      calc closure (Ioo t M.T) ⊆ closure (closure (Ioo t M.T ∩ Set.range (Rat.cast : ℚ → ℝ))) :=
            closure_mono h1
        _ = closure (Ioo t M.T ∩ Set.range (Rat.cast : ℚ → ℝ)) := closure_closure
        _ ⊆ closure D := closure_mono (Set.subset_insert _ _)
    · intro s hs
      have : s = t := le_antisymm (by linarith [hs.2, not_lt.mp h]) hs.1
      rw [this]
      exact subset_closure (Set.mem_insert _ _)
  have hae : ∀ᵐ ω ∂P, ∀ s ∈ D, X s ω - Y s ω = 0 + ∫ u in t..s, M.r * (X u ω - Y u ω) := by
    rw [ae_ball_iff hDc]
    intro s hs
    have hs' := hDsub hs
    filter_upwards [hXeq s hs', hYeq s hs', hI (s - t).toNNReal, hXc, hYc, hW.cont]
      with ω h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3]
    have hsub : uIcc t s ⊆ Icc t M.T := by
      rw [uIcc_of_le hs'.1]; exact Icc_subset_Icc le_rfl hs'.2
    have hπ : ContinuousOn (fun u => piStar M c u 0 (betaZ M W z t β u ω) * (z - M.r))
        (Icc t M.T) :=
      ((pi_cont hc W z t β ω h6).mono (Icc_subset_Icc ht.1 le_rfl)).mul continuousOn_const
    have i1 : IntervalIntegrable (fun u => M.r * X u ω +
        piStar M c u (X u ω) (betaZ M W z t β u ω) * (z - M.r)) volume t s :=
      ContinuousOn.intervalIntegrable (((continuousOn_const.mul h4).add hπ).mono hsub)
    have i2 : IntervalIntegrable (fun u => M.r * Y u ω +
        piStar M c u (Y u ω) (betaZ M W z t β u ω) * (z - M.r)) volume t s :=
      ContinuousOn.intervalIntegrable (((continuousOn_const.mul h5).add hπ).mono hsub)
    have e := intervalIntegral.integral_sub i1 i2
    have e2 : ∫ u in t..s, ((M.r * X u ω + piStar M c u (X u ω) (betaZ M W z t β u ω) * (z - M.r))
        - (M.r * Y u ω + piStar M c u (Y u ω) (betaZ M W z t β u ω) * (z - M.r)))
        = ∫ u in t..s, M.r * (X u ω - Y u ω) := by
      apply intervalIntegral.integral_congr
      intro u _
      simp only [piStar_eq]
      ring
    rw [e2] at e
    linarith
  filter_upwards [hae, hXc, hYc] with ω h1 h2 h3
  have hDf : ContinuousOn (fun s => X s ω - Y s ω) (Icc t M.T) := h2.sub h3
  have hF : ContinuousOn (fun s => 0 + ∫ u in t..s, M.r * (X u ω - Y u ω)) (Icc t M.T) :=
    fun s hs => ((ftc_right hT (continuousOn_const.mul hDf) hs).const_add 0).continuousWithinAt
  have hEq : EqOn (fun s => X s ω - Y s ω) (fun s => 0 + ∫ u in t..s, M.r * (X u ω - Y u ω))
      (Icc t M.T) :=
    Set.EqOn.of_subset_closure (fun s hs => h1 s hs) hDf hF hDsub hclos
  have hlin := lin_unique hT hDf hEq
  intro s hs
  have := hlin s hs
  simp only [zero_mul] at this
  linarith

end Main

end PiI

namespace SmoothAmbEq.Gaussian

theorem pi_star_condition_i' (M : Model) (a : ℝ) (ha : IsAlphaStar M a)
    (hα : max a (1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T))) < M.α) (c : Coeffs)
    (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) :
    AdmissibleI M P W (piStar M c) := by
  intro z t ht x β
  exact ⟨PiI.pi_exists M c hc P W hW z ht x β,
    fun X Y hX hY => PiI.pi_unique M c hc P W hW z ht x β X Y hX hY⟩

end SmoothAmbEq.Gaussian



open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Interval

namespace S3M

open SmoothAmbEq.Gaussian PiI

/-! ## The generator of `g^z` in closed form -/

/-- the factor `L` with `𝒜^{z,p} g^z = g^z (p - π*) L` -/
noncomputable def LL (M : Model) (c : Coeffs) (z s p b : ℝ) : ℝ :=
  -M.k * Real.exp (M.r * (M.T - s)) * (z - M.r)
    - M.k * Real.exp (M.r * (M.T - s)) * M.ζ s * (c.m₁ s * b + c.m₂ s * z + c.m₄ s)
    + 1 / 2 * M.σ ^ 2 * M.k ^ 2 * Real.exp (M.r * (M.T - s)) ^ 2 * (p + piStar M c s 0 b)

/-- The generator is quadratic in the action. -/
lemma gen_sub (M : Model) (c : Coeffs) (z p q t x β : ℝ) :
    gen M z p (gz M c z) t x β = gen M z q (gz M c z) t x β
      + gz M c z t x β * (p - q) * (-M.k * Real.exp (M.r * (M.T - t)) * (z - M.r)
        - M.k * Real.exp (M.r * (M.T - t)) * M.ζ t * (c.m₁ t * β + c.m₂ t * z + c.m₄ t)
        + 1 / 2 * M.σ ^ 2 * M.k ^ 2 * Real.exp (M.r * (M.T - t)) ^ 2 * (p + q)) := by
  set E : ℝ := Real.exp (M.r * (M.T - t)) with hE
  set fb : ℝ := c.m₁ t * β + c.m₂ t * z + c.m₄ t with hfb
  have dx : ∀ y b : ℝ, HasDerivAt (fun y => gz M c z t y b) (gz M c z t y b * (-M.k * E)) y := by
    intro y b
    have := ((((hasDerivAt_id' y).const_mul (-M.k * E)).add_const (fz c z t b)).exp).const_mul
      (-(1 / M.k))
    refine this.congr_deriv ?_
    simp only [gz, hE]; ring
  have Dx : ∀ b : ℝ, deriv (fun y => gz M c z t y b) = fun y => gz M c z t y b * (-M.k * E) :=
    fun b => funext fun y => (dx y b).deriv
  have dxx : deriv (fun y => deriv (fun y' => gz M c z t y' β) y) x
      = gz M c z t x β * (-M.k * E) * (-M.k * E) := by
    rw [Dx β]; exact ((dx x β).mul_const _).deriv
  have dfz : ∀ b : ℝ, HasDerivAt (fun b => fz c z t b) (c.m₁ t * b + c.m₂ t * z + c.m₄ t) b := by
    intro b
    have := ((((((hasDerivAt_pow 2 b).const_mul (1 / 2 * c.m₁ t)).add
      (((hasDerivAt_id' b).const_mul (c.m₂ t)).mul_const z)).add_const
      (1 / 2 * c.m₃ t * z ^ 2)).add ((hasDerivAt_id' b).const_mul (c.m₄ t))).add_const
      (c.m₅ t * z)).add_const (c.m₆ t)
    refine this.congr_deriv ?_
    push_cast; ring
  have db : ∀ y b : ℝ, HasDerivAt (fun b => gz M c z t y b)
      (gz M c z t y b * (c.m₁ t * b + c.m₂ t * z + c.m₄ t)) b := by
    intro y b
    have := ((((dfz b).const_add (-M.k * E * y)).exp).const_mul (-(1 / M.k)))
    refine this.congr_deriv ?_
    simp only [gz, hE]; ring
  have dxb : deriv (fun b => deriv (fun y => gz M c z t y b) x) β
      = gz M c z t x β * fb * (-M.k * E) := by
    have e : (fun b => deriv (fun y => gz M c z t y b) x) = fun b => gz M c z t x b * (-M.k * E) :=
      funext fun b => by rw [Dx b]
    rw [e, ((db x β).mul_const _).deriv]
  unfold gen
  rw [dxx, dxb, Dx β]
  ring

/-- `𝒜^{z,p} g^z(s, x, b) = g^z(s, x, b) (p - π*(s, b)) L(s, p, b)` on `[0, T]`. -/
lemma gen_eq {M : Model} {c : Coeffs} (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P)
    (z p : ℝ) {s : ℝ} (hs : s ∈ Icc 0 M.T) (x b : ℝ) :
    gen M z p (gz M c z) s x b = gz M c z s x b * (p - piStar M c s 0 b) * LL M c z s p b := by
  have h0 := (lemma_5_3 M c hc P W hW).2.2.1 z s hs x b
  have hπ : piStar M c s x b = piStar M c s 0 b := rfl
  rw [gen_sub M c z p (piStar M c s x b) s x b, h0, zero_add, hπ]
  rfl


/-! ## Elementary inequalities -/

/-- a Young-type inequality: `e^y V ≤ e^{(1+1/m) y} + V^{m+1}` -/
lemma young_exp {m : ℕ} (hm : 1 ≤ m) (y : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    Real.exp y * V ≤ Real.exp ((1 + 1 / (m : ℝ)) * y) + V ^ (m + 1) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases h : V ≤ Real.exp (y / m)
  · have e : Real.exp ((1 + 1 / (m : ℝ)) * y) = Real.exp y * Real.exp (y / m) := by
      rw [← Real.exp_add]; congr 1; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left h (Real.exp_pos y).le
    have : 0 ≤ V ^ (m + 1) := pow_nonneg hV _
    linarith
  · push Not at h
    have h1 : Real.exp y < V ^ m := by
      have e : Real.exp y = Real.exp (y / m) ^ m := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
      rw [e]
      exact pow_lt_pow_left₀ h (Real.exp_pos _).le (by omega)
    have hVp : 0 < V := lt_trans (Real.exp_pos _) h
    have : Real.exp y * V ≤ V ^ m * V := mul_le_mul_of_nonneg_right h1.le hVp.le
    rw [pow_succ]
    have : 0 < Real.exp ((1 + 1 / (m : ℝ)) * y) := Real.exp_pos _
    linarith

lemma pow3_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (n : ℕ) :
    (a + b + c) ^ n ≤ 3 ^ n * (a ^ n + b ^ n + c ^ n) := by
  have hmax : a + b + c ≤ 3 * max a (max b c) := by
    have := le_max_left a (max b c)
    have := le_max_left b c
    have := le_max_right b c
    have := le_max_right a (max b c)
    linarith
  have hmn : max a (max b c) ^ n ≤ a ^ n + b ^ n + c ^ n := by
    have pa := pow_nonneg ha n
    have pb := pow_nonneg hb n
    have pc := pow_nonneg hc n
    rcases le_total a (max b c) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total b c with h2 | h2
      · rw [max_eq_right h2]; linarith
      · rw [max_eq_left h2]; linarith
    · rw [max_eq_left h1]; linarith
  calc (a + b + c) ^ n ≤ (3 * max a (max b c)) ^ n :=
        pow_le_pow_left₀ (by positivity) hmax n
    _ = 3 ^ n * max a (max b c) ^ n := by rw [mul_pow]
    _ ≤ 3 ^ n * (a ^ n + b ^ n + c ^ n) := by gcongr

lemma exp_mono_le_one_add {δ δ' y : ℝ} (hδ' : 0 ≤ δ') (h : δ' ≤ δ) :
    Real.exp (δ' * y) ≤ 1 + Real.exp (δ * y) := by
  rcases le_total y 0 with hy | hy
  · have : Real.exp (δ' * y) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hδ' hy)
    have := Real.exp_pos (δ * y); linarith
  · have : Real.exp (δ' * y) ≤ Real.exp (δ * y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hy)
    linarith

/-- the polynomial-times-Gaussian factor -/
lemma V_pow_le (n : ℕ) (c b p : ℝ) (hc : 0 ≤ c) :
    Real.exp (c * b ^ 2) * (1 + b ^ 2 + p ^ 2) ^ n ≤
      3 ^ n * (2 + (n.factorial : ℝ)) * (Real.exp ((2 * c + 1) * b ^ 2) + p ^ (4 * n)) := by
  have h3 := pow3_le zero_le_one (sq_nonneg b) (sq_nonneg p) n
  have hf : (b ^ 2) ^ n ≤ n.factorial * Real.exp (b ^ 2) := by
    have := Real.pow_div_factorial_le_exp (b ^ 2) (sq_nonneg b) n
    have hfp : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [div_le_iff₀ hfp] at this; linarith
  have e1 : Real.exp (c * b ^ 2) * Real.exp (b ^ 2) ≤ Real.exp ((2 * c + 1) * b ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg b]
  have e0 : Real.exp (c * b ^ 2) ≤ Real.exp ((2 * c + 1) * b ^ 2) := by
    apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg b]
  have e2 : Real.exp (c * b ^ 2) * (p ^ 2) ^ n ≤
      Real.exp ((2 * c + 1) * b ^ 2) + p ^ (4 * n) := by
    have hq : (p ^ 2) ^ n * (p ^ 2) ^ n = p ^ (4 * n) := by
      rw [← pow_add, ← pow_mul]; ring_nf
    have hq2 : Real.exp (c * b ^ 2) * Real.exp (c * b ^ 2) ≤ Real.exp ((2 * c + 1) * b ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg b]
    nlinarith [sq_nonneg (Real.exp (c * b ^ 2) - (p ^ 2) ^ n), pow_nonneg (sq_nonneg p) n,
      Real.exp_pos (c * b ^ 2)]
  have hE := Real.exp_pos (c * b ^ 2)
  have hfac : (0 : ℝ) ≤ n.factorial := by positivity
  have h3n : (0 : ℝ) < 3 ^ n := by positivity
  have hp4 : 0 ≤ p ^ (4 * n) := by
    rw [show 4 * n = 2 * (2 * n) by ring, pow_mul]; positivity
  calc Real.exp (c * b ^ 2) * (1 + b ^ 2 + p ^ 2) ^ n
      ≤ Real.exp (c * b ^ 2) * (3 ^ n * (1 ^ n + (b ^ 2) ^ n + (p ^ 2) ^ n)) :=
        mul_le_mul_of_nonneg_left h3 hE.le
    _ = 3 ^ n * (Real.exp (c * b ^ 2) + Real.exp (c * b ^ 2) * (b ^ 2) ^ n
          + Real.exp (c * b ^ 2) * (p ^ 2) ^ n) := by rw [one_pow]; ring
    _ ≤ 3 ^ n * (Real.exp ((2 * c + 1) * b ^ 2) + n.factorial * Real.exp ((2 * c + 1) * b ^ 2)
          + (Real.exp ((2 * c + 1) * b ^ 2) + p ^ (4 * n))) := by
        have hb2 : Real.exp (c * b ^ 2) * (b ^ 2) ^ n
            ≤ n.factorial * Real.exp ((2 * c + 1) * b ^ 2) :=
          calc Real.exp (c * b ^ 2) * (b ^ 2) ^ n
              ≤ Real.exp (c * b ^ 2) * (n.factorial * Real.exp (b ^ 2)) :=
                mul_le_mul_of_nonneg_left hf hE.le
            _ = n.factorial * (Real.exp (c * b ^ 2) * Real.exp (b ^ 2)) := by ring
            _ ≤ n.factorial * Real.exp ((2 * c + 1) * b ^ 2) :=
                mul_le_mul_of_nonneg_left e1 hfac
        apply mul_le_mul_of_nonneg_left _ h3n.le
        linarith
    _ ≤ 3 ^ n * (2 + (n.factorial : ℝ)) * (Real.exp ((2 * c + 1) * b ^ 2) + p ^ (4 * n)) := by
        have hEE := Real.exp_pos ((2 * c + 1) * b ^ 2)
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ h3n.le
        nlinarith


/-! ## Bounds on the coefficients -/

lemma bnd_on {f : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    ∃ B, ∀ s ∈ Icc 0 T, |f s| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨B, fun s hs => by simpa [Real.norm_eq_abs] using hB s hs⟩

/-- uniform bounds for the data of the candidate on `[0, T]` -/
lemma coef_bound {M : Model} {c : Coeffs} (hc : SolvesODE510 M c) :
    ∃ K, 1 ≤ K ∧ ∀ s ∈ Icc 0 M.T, |c.m₁ s| ≤ K ∧ |c.m₂ s| ≤ K ∧ |c.m₃ s| ≤ K ∧
      |c.m₄ s| ≤ K ∧ |c.m₅ s| ≤ K ∧ |c.m₆ s| ≤ K ∧ |AA M c s| ≤ K ∧ |M.ζ s| ≤ K ∧
      |Real.exp (M.r * (M.T - s))| ≤ K := by
  have hAA := (c1_AA hc).cont
  obtain ⟨-, h1, h2, h3, h4, h5, h6, -⟩ := hc
  obtain ⟨B1, hB1⟩ := bnd_on (fun s hs => (h1 s hs).continuousWithinAt)
  obtain ⟨B2, hB2⟩ := bnd_on (fun s hs => (h2 s hs).continuousWithinAt)
  obtain ⟨B3, hB3⟩ := bnd_on (fun s hs => (h3 s hs).continuousWithinAt)
  obtain ⟨B4, hB4⟩ := bnd_on (fun s hs => (h4 s hs).continuousWithinAt)
  obtain ⟨B5, hB5⟩ := bnd_on (fun s hs => (h5 s hs).continuousWithinAt)
  obtain ⟨B6, hB6⟩ := bnd_on (fun s hs => (h6 s hs).continuousWithinAt)
  obtain ⟨B7, hB7⟩ := bnd_on hAA
  obtain ⟨B8, hB8⟩ := bnd_on (c1_zeta M).cont
  obtain ⟨B9, hB9⟩ := bnd_on (f := fun s => Real.exp (M.r * (M.T - s)))
    (by fun_prop : Continuous fun s => Real.exp (M.r * (M.T - s))).continuousOn
  refine ⟨1 + |B1| + |B2| + |B3| + |B4| + |B5| + |B6| + |B7| + |B8| + |B9|, ?_, fun s hs => ?_⟩
  · have := abs_nonneg B1; have := abs_nonneg B2; have := abs_nonneg B3
    have := abs_nonneg B4; have := abs_nonneg B5; have := abs_nonneg B6
    have := abs_nonneg B7; have := abs_nonneg B8; have := abs_nonneg B9
    linarith
  have := abs_nonneg B1; have := abs_nonneg B2; have := abs_nonneg B3
  have := abs_nonneg B4; have := abs_nonneg B5; have := abs_nonneg B6
  have := abs_nonneg B7; have := abs_nonneg B8; have := abs_nonneg B9
  have l1 := (hB1 s hs).trans (le_abs_self B1)
  have l2 := (hB2 s hs).trans (le_abs_self B2)
  have l3 := (hB3 s hs).trans (le_abs_self B3)
  have l4 := (hB4 s hs).trans (le_abs_self B4)
  have l5 := (hB5 s hs).trans (le_abs_self B5)
  have l6 := (hB6 s hs).trans (le_abs_self B6)
  have l7 := (hB7 s hs).trans (le_abs_self B7)
  have l8 := (hB8 s hs).trans (le_abs_self B8)
  have l9 := (hB9 s hs).trans (le_abs_self B9)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

/-- `f^z(s, b) ≤ 2K(1 + z²) + 2K b²` -/
lemma fz_le2 {c : Coeffs} {K s : ℝ} (hK : 0 ≤ K) (h1 : |c.m₁ s| ≤ K) (h2 : |c.m₂ s| ≤ K)
    (h3 : |c.m₃ s| ≤ K) (h4 : |c.m₄ s| ≤ K) (h5 : |c.m₅ s| ≤ K) (h6 : |c.m₆ s| ≤ K)
    (z b : ℝ) : fz c z s b ≤ 2 * K * (1 + z ^ 2) + 2 * K * b ^ 2 := by
  unfold fz
  have a1 := abs_le.mp h1; have a2 := abs_le.mp h2; have a3 := abs_le.mp h3
  have a4 := abs_le.mp h4; have a5 := abs_le.mp h5; have a6 := abs_le.mp h6
  have t1 : 1 / 2 * c.m₁ s * b ^ 2 ≤ 1 / 2 * K * b ^ 2 := by nlinarith [sq_nonneg b]
  have t2 : c.m₂ s * b * z ≤ K * ((b ^ 2 + z ^ 2) / 2) := by
    have : c.m₂ s * (b * z) ≤ K * |b * z| := by
      calc c.m₂ s * (b * z) ≤ |c.m₂ s * (b * z)| := le_abs_self _
        _ = |c.m₂ s| * |b * z| := abs_mul _ _
        _ ≤ K * |b * z| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    have hbz : |b * z| ≤ (b ^ 2 + z ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|b| - |z|), sq_abs b, sq_abs z]
    have := mul_le_mul_of_nonneg_left hbz hK
    nlinarith
  have t3 : 1 / 2 * c.m₃ s * z ^ 2 ≤ 1 / 2 * K * z ^ 2 := by nlinarith [sq_nonneg z]
  have t4 : c.m₄ s * b ≤ K * ((1 + b ^ 2) / 2) := by
    have : c.m₄ s * b ≤ K * |b| := by
      calc c.m₄ s * b ≤ |c.m₄ s * b| := le_abs_self _
        _ = |c.m₄ s| * |b| := abs_mul _ _
        _ ≤ K * |b| := mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
    have hb : |b| ≤ (1 + b ^ 2) / 2 := by nlinarith [sq_nonneg (|b| - 1), sq_abs b]
    nlinarith
  have t5 : c.m₅ s * z ≤ K * ((1 + z ^ 2) / 2) := by
    have : c.m₅ s * z ≤ K * |z| := by
      calc c.m₅ s * z ≤ |c.m₅ s * z| := le_abs_self _
        _ = |c.m₅ s| * |z| := abs_mul _ _
        _ ≤ K * |z| := mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
    have hz : |z| ≤ (1 + z ^ 2) / 2 := by nlinarith [sq_nonneg (|z| - 1), sq_abs z]
    nlinarith
  nlinarith [sq_nonneg b, sq_nonneg z]


/-! ## The pointwise bound for `(𝒜^{z,p} g^z)²` -/

noncomputable def A1 (M : Model) (K : ℝ) : ℝ := 1 + K + K * |M.r|

noncomputable def A2 (M : Model) (K : ℝ) : ℝ :=
  M.k * K * (1 + |M.r|) + M.k * K ^ 3 + 1 / 2 * M.σ ^ 2 * M.k ^ 2 * K ^ 2 * A1 M K

/-- the constant of the pointwise bound -/
noncomputable def Kz (M : Model) (K z : ℝ) (m : ℕ) : ℝ :=
  16 * (A1 M K * A2 M K) ^ 2 * (1 / M.k) ^ 2 * (1 + z ^ 2) ^ 2 * Real.exp (4 * K * (1 + z ^ 2))
    * (3 ^ (2 * (m + 1)) * (2 + ((2 * (m + 1)).factorial : ℝ)))

/-- the Gaussian exponent of the pointwise bound -/
noncomputable def c2 (K : ℝ) (m : ℕ) : ℝ := 2 * (4 * K * ((m : ℝ) + 1)) + 1

lemma Kz_nonneg (M : Model) {K : ℝ} (z : ℝ) (m : ℕ) : 0 ≤ Kz M K z m := by
  unfold Kz; positivity

lemma gen_pt_le {M : Model} {c : Coeffs} {K s : ℝ} (hK : 1 ≤ K) (h1 : |c.m₁ s| ≤ K)
    (h2 : |c.m₂ s| ≤ K) (h3 : |c.m₃ s| ≤ K) (h4 : |c.m₄ s| ≤ K) (h5 : |c.m₅ s| ≤ K)
    (h6 : |c.m₆ s| ≤ K) (h7 : |AA M c s| ≤ K) (h8 : |M.ζ s| ≤ K)
    (h9 : |Real.exp (M.r * (M.T - s))| ≤ K) {m : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    (hδ : 2 * (1 + 1 / (m : ℝ)) ≤ δ) (z p x b : ℝ) :
    (gz M c z s x b * (p - piStar M c s 0 b) * LL M c z s p b) ^ 2 ≤
      Kz M K z m * (1 + Real.exp (-δ * M.k * Real.exp (M.r * (M.T - s)) * x)
        + Real.exp (c2 K m * b ^ 2) + p ^ (8 * (m + 1))) := by
  have hk := M.hk
  have hK0 : 0 ≤ K := by linarith
  set E := Real.exp (M.r * (M.T - s)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set u : ℝ := 1 + |z| + |b| + |p| with hu
  have hu1 : 1 ≤ u := by
    have := abs_nonneg z; have := abs_nonneg b; have := abs_nonneg p; linarith
  have hzu : |z| ≤ u := by have := abs_nonneg b; have := abs_nonneg p; linarith
  have hbu : |b| ≤ u := by have := abs_nonneg z; have := abs_nonneg p; linarith
  have hpu : |p| ≤ u := by have := abs_nonneg z; have := abs_nonneg b; linarith
  have hr0 := abs_nonneg M.r
  -- `π*`
  have hpi : |piStar M c s 0 b| ≤ K * |b| + K * |M.r| := by
    rw [piStar_eq, abs_mul]
    calc |AA M c s| * |b - M.r| ≤ K * (|b| + |M.r|) :=
          mul_le_mul h7 (abs_sub _ _) (abs_nonneg _) hK0
      _ = _ := by ring
  have hpiu : |piStar M c s 0 b| ≤ (K + K * |M.r|) * u := by
    nlinarith [mul_le_mul_of_nonneg_left hbu hK0, mul_le_mul_of_nonneg_left hu1
      (mul_nonneg hK0 hr0)]
  have hd : |p - piStar M c s 0 b| ≤ A1 M K * u := by
    unfold A1
    calc |p - piStar M c s 0 b| ≤ |p| + |piStar M c s 0 b| := abs_sub _ _
      _ ≤ u + (K + K * |M.r|) * u := add_le_add hpu hpiu
      _ = _ := by ring
  have hpq : |p + piStar M c s 0 b| ≤ A1 M K * u := by
    unfold A1
    calc |p + piStar M c s 0 b| ≤ |p| + |piStar M c s 0 b| := abs_add_le _ _
      _ ≤ u + (K + K * |M.r|) * u := add_le_add hpu hpiu
      _ = _ := by ring
  -- `L`
  have hEK : E ≤ K := (le_abs_self E).trans h9
  have hlin : |c.m₁ s * b + c.m₂ s * z + c.m₄ s| ≤ K * u := by
    calc |c.m₁ s * b + c.m₂ s * z + c.m₄ s| ≤ |c.m₁ s| * |b| + |c.m₂ s| * |z| + |c.m₄ s| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
          rw [abs_mul, abs_mul]
      _ ≤ K * u := by
          have e1 := mul_le_mul_of_nonneg_right h1 (abs_nonneg b)
          have e2 := mul_le_mul_of_nonneg_right h2 (abs_nonneg z)
          have : |b| + |z| + 1 ≤ u := by linarith [abs_nonneg p]
          have e4 := mul_le_mul_of_nonneg_left this hK0
          nlinarith
  have hT1 : |-M.k * E * (z - M.r)| ≤ M.k * K * (1 + |M.r|) * u := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hk, abs_of_pos hE0]
    have : |z - M.r| ≤ (1 + |M.r|) * u := by
      calc |z - M.r| ≤ |z| + |M.r| := abs_sub _ _
        _ ≤ u + |M.r| * u := add_le_add hzu (le_mul_of_one_le_right hr0 hu1)
        _ = _ := by ring
    calc M.k * E * |z - M.r| ≤ M.k * K * ((1 + |M.r|) * u) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hEK hk.le) this (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hT2 : |M.k * E * M.ζ s * (c.m₁ s * b + c.m₂ s * z + c.m₄ s)| ≤ M.k * K ^ 3 * u := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hk, abs_of_pos hE0]
    calc M.k * E * |M.ζ s| * |c.m₁ s * b + c.m₂ s * z + c.m₄ s| ≤ M.k * K * K * (K * u) := by
          gcongr
      _ = _ := by ring
  have hT3 : |1 / 2 * M.σ ^ 2 * M.k ^ 2 * E ^ 2 * (p + piStar M c s 0 b)| ≤
      1 / 2 * M.σ ^ 2 * M.k ^ 2 * K ^ 2 * (A1 M K * u) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 * M.σ ^ 2 * M.k ^ 2 * E ^ 2)]
    have : E ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hE0.le hEK 2
    gcongr
  have hL : |LL M c z s p b| ≤ A2 M K * u := by
    unfold LL A2
    rw [← hE]
    calc |-M.k * E * (z - M.r) - M.k * E * M.ζ s * (c.m₁ s * b + c.m₂ s * z + c.m₄ s)
          + 1 / 2 * M.σ ^ 2 * M.k ^ 2 * E ^ 2 * (p + piStar M c s 0 b)|
        ≤ |-M.k * E * (z - M.r)| + |M.k * E * M.ζ s * (c.m₁ s * b + c.m₂ s * z + c.m₄ s)|
          + |1 / 2 * M.σ ^ 2 * M.k ^ 2 * E ^ 2 * (p + piStar M c s 0 b)| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ _ := by
          have := add_le_add (add_le_add hT1 hT2) hT3
          linarith
  -- `g^z`
  set f := fz c z s b with hf
  have hfb := fz_le2 hK0 h1 h2 h3 h4 h5 h6 z b
  have hg2 : gz M c z s x b ^ 2 = (1 / M.k) ^ 2 * Real.exp (2 * (-M.k * E * x))
      * Real.exp (2 * f) := by
    unfold gz
    rw [← hE, ← hf]
    rw [mul_pow, neg_sq, ← Real.exp_nat_mul, mul_assoc ((1 / M.k) ^ 2), ← Real.exp_add]
    congr 2; push_cast; ring
  have hexpf : Real.exp (2 * f) ≤ Real.exp (4 * K * (1 + z ^ 2)) * Real.exp (4 * K * b ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  -- the action part
  have hdl : (p - piStar M c s 0 b) ^ 2 * LL M c z s p b ^ 2 ≤
      16 * (A1 M K * A2 M K) ^ 2 * (1 + z ^ 2) ^ 2 * (1 + b ^ 2 + p ^ 2) ^ 2 := by
    have e1 : (p - piStar M c s 0 b) ^ 2 ≤ (A1 M K * u) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    have e2 : LL M c z s p b ^ 2 ≤ (A2 M K * u) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hL 2
    have hu2 : u ^ 2 ≤ 4 * ((1 + z ^ 2) * (1 + b ^ 2 + p ^ 2)) := by
      have : u ^ 2 ≤ 4 * (1 + z ^ 2 + b ^ 2 + p ^ 2) := by
        rw [hu]
        linarith [sq_abs z, sq_abs b, sq_abs p, sq_nonneg (|z| - |b|), sq_nonneg (|z| - |p|),
          sq_nonneg (|b| - |p|), sq_nonneg (|z| - 1), sq_nonneg (|b| - 1), sq_nonneg (|p| - 1)]
      linarith [mul_nonneg (sq_nonneg z) (add_nonneg (sq_nonneg b) (sq_nonneg p))]
    have hu4 : u ^ 4 ≤ 16 * ((1 + z ^ 2) ^ 2 * (1 + b ^ 2 + p ^ 2) ^ 2) := by
      have := pow_le_pow_left₀ (sq_nonneg u) hu2 2
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ ≤ _ := this
        _ = _ := by ring
    calc (p - piStar M c s 0 b) ^ 2 * LL M c z s p b ^ 2
        ≤ (A1 M K * u) ^ 2 * (A2 M K * u) ^ 2 :=
          mul_le_mul e1 e2 (sq_nonneg _) (sq_nonneg _)
      _ = (A1 M K * A2 M K) ^ 2 * u ^ 4 := by ring
      _ ≤ (A1 M K * A2 M K) ^ 2 * (16 * ((1 + z ^ 2) ^ 2 * (1 + b ^ 2 + p ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left hu4 (sq_nonneg _)
      _ = _ := by ring
  -- Young
  set V := Real.exp (4 * K * b ^ 2) * (1 + b ^ 2 + p ^ 2) ^ 2 with hV
  have hV0 : 0 ≤ V := by positivity
  have hy := young_exp hm (2 * (-M.k * E * x)) hV0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ' : Real.exp ((1 + 1 / (m : ℝ)) * (2 * (-M.k * E * x))) ≤
      1 + Real.exp (-δ * M.k * E * x) := by
    have := exp_mono_le_one_add (y := -M.k * E * x) (by positivity) hδ
    calc Real.exp ((1 + 1 / (m : ℝ)) * (2 * (-M.k * E * x)))
        = Real.exp (2 * (1 + 1 / (m : ℝ)) * (-M.k * E * x)) := by ring_nf
      _ ≤ 1 + Real.exp (δ * (-M.k * E * x)) := this
      _ = _ := by ring_nf
  have hVp : V ^ (m + 1) ≤ 3 ^ (2 * (m + 1)) * (2 + ((2 * (m + 1)).factorial : ℝ)) *
      (Real.exp (c2 K m * b ^ 2) + p ^ (8 * (m + 1))) := by
    have e : V ^ (m + 1) = Real.exp ((4 * K * ((m : ℝ) + 1)) * b ^ 2) *
        (1 + b ^ 2 + p ^ 2) ^ (2 * (m + 1)) := by
      rw [hV, mul_pow, ← Real.exp_nat_mul, ← pow_mul]
      congr 2; push_cast; ring
    rw [e]
    have := V_pow_le (2 * (m + 1)) (4 * K * ((m : ℝ) + 1)) b p (by positivity)
    unfold c2
    rw [show 4 * (2 * (m + 1)) = 8 * (m + 1) by ring] at this
    exact this
  -- assemble
  set Cst := 3 ^ (2 * (m + 1)) * (2 + ((2 * (m + 1)).factorial : ℝ)) with hCst
  have hC1 : 1 ≤ Cst := by
    have h1 : (1 : ℝ) ≤ 3 ^ (2 * (m + 1)) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 2 + ((2 * (m + 1)).factorial : ℝ) := by
      have : (0 : ℝ) ≤ ((2 * (m + 1)).factorial : ℝ) := by positivity
      linarith
    exact one_le_mul_of_one_le_of_one_le h1 h2
  set B0 := 16 * (A1 M K * A2 M K) ^ 2 * (1 / M.k) ^ 2 * (1 + z ^ 2) ^ 2 *
    Real.exp (4 * K * (1 + z ^ 2)) with hB0
  have hB00 : 0 ≤ B0 := by positivity
  have hKz : Kz M K z m = B0 * Cst := by rw [hB0, hCst]; rfl
  have hp8 : 0 ≤ p ^ (8 * (m + 1)) := by
    rw [show 8 * (m + 1) = 2 * (4 * (m + 1)) by ring, pow_mul]; positivity
  have hmain : (gz M c z s x b * (p - piStar M c s 0 b) * LL M c z s p b) ^ 2 ≤
      B0 * (Real.exp (2 * (-M.k * E * x)) * V) := by
    have e : (gz M c z s x b * (p - piStar M c s 0 b) * LL M c z s p b) ^ 2 =
        gz M c z s x b ^ 2 * ((p - piStar M c s 0 b) ^ 2 * LL M c z s p b ^ 2) := by ring
    rw [e, hg2]
    have hE2 := Real.exp_pos (2 * (-M.k * E * x))
    calc (1 / M.k) ^ 2 * Real.exp (2 * (-M.k * E * x)) * Real.exp (2 * f) *
          ((p - piStar M c s 0 b) ^ 2 * LL M c z s p b ^ 2)
        ≤ (1 / M.k) ^ 2 * Real.exp (2 * (-M.k * E * x)) *
          (Real.exp (4 * K * (1 + z ^ 2)) * Real.exp (4 * K * b ^ 2)) *
          (16 * (A1 M K * A2 M K) ^ 2 * (1 + z ^ 2) ^ 2 * (1 + b ^ 2 + p ^ 2) ^ 2) := by
          gcongr
      _ = B0 * (Real.exp (2 * (-M.k * E * x)) * V) := by rw [hB0, hV]; ring
  rw [hKz]
  calc (gz M c z s x b * (p - piStar M c s 0 b) * LL M c z s p b) ^ 2
      ≤ B0 * (Real.exp (2 * (-M.k * E * x)) * V) := hmain
    _ ≤ B0 * ((1 + Real.exp (-δ * M.k * E * x)) +
          Cst * (Real.exp (c2 K m * b ^ 2) + p ^ (8 * (m + 1)))) := by
        gcongr
        exact hy.trans (add_le_add hδ' hVp)
    _ ≤ B0 * Cst * (1 + Real.exp (-δ * M.k * E * x) + Real.exp (c2 K m * b ^ 2)
          + p ^ (8 * (m + 1))) := by
        have ea := Real.exp_pos (-δ * M.k * E * x)
        have eb := Real.exp_pos (c2 K m * b ^ 2)
        have key : (1 + Real.exp (-δ * M.k * E * x)) +
            Cst * (Real.exp (c2 K m * b ^ 2) + p ^ (8 * (m + 1))) ≤
            Cst * (1 + Real.exp (-δ * M.k * E * x) + Real.exp (c2 K m * b ^ 2)
              + p ^ (8 * (m + 1))) := by
          have : (1 + Real.exp (-δ * M.k * E * x)) ≤ Cst * (1 + Real.exp (-δ * M.k * E * x)) :=
            le_mul_of_one_le_left (by positivity) hC1
          linarith
        calc _ ≤ B0 * (Cst * (1 + Real.exp (-δ * M.k * E * x) + Real.exp (c2 K m * b ^ 2)
              + p ^ (8 * (m + 1)))) := mul_le_mul_of_nonneg_left key hB00
          _ = _ := by ring

end S3M



open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Interval

namespace S3Meas

/-- dyadic grid point above `s` inside `[a, b]` -/
noncomputable def qn (a b : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  min b (a + (⌈(s - a) * 2 ^ n⌉₊ : ℝ) / 2 ^ n)

lemma qn_mem {a b : ℝ} (hab : a ≤ b) (n : ℕ) (s : ℝ) : qn a b n s ∈ Icc a b := by
  unfold qn
  refine ⟨le_min hab ?_, min_le_left _ _⟩
  have : (0 : ℝ) ≤ (⌈(s - a) * 2 ^ n⌉₊ : ℝ) / 2 ^ n := by positivity
  linarith

lemma qn_tendsto {a b s : ℝ} (hs : s ∈ Icc a b) :
    Tendsto (fun n => qn a b n s) atTop (𝓝 s) := by
  have hlow : ∀ n, s ≤ qn a b n s := by
    intro n
    unfold qn
    refine le_min hs.2 ?_
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have := Nat.le_ceil ((s - a) * 2 ^ n)
    have : s - a ≤ (⌈(s - a) * 2 ^ n⌉₊ : ℝ) / 2 ^ n := by
      rw [le_div_iff₀ h2]; exact this
    linarith
  have hup : ∀ n, qn a b n s ≤ s + (1 / 2) ^ n := by
    intro n
    unfold qn
    refine (min_le_right _ _).trans ?_
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have hsa : 0 ≤ (s - a) * 2 ^ n := mul_nonneg (by linarith [hs.1]) h2.le
    have := Nat.ceil_lt_add_one hsa
    have : (⌈(s - a) * 2 ^ n⌉₊ : ℝ) / 2 ^ n ≤ s - a + (1 / 2) ^ n := by
      rw [div_le_iff₀ h2, add_mul, one_div_pow, one_div_mul_cancel h2.ne']
      linarith
    linarith
  have hlim : Tendsto (fun n : ℕ => s + (1 / 2 : ℝ) ^ n) atTop (𝓝 s) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_add s
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlow hup

/-- A process with a.e. continuous paths on `[a, b]` and a.e.-measurable time slices is jointly
a.e.-measurable on `Ω × S` for `S ⊆ [a, b]`. -/
lemma joint_aem {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] (Y : ℝ → Ω → ℝ)
    {a b : ℝ} (hab : a ≤ b) (hY : ∀ s ∈ Icc a b, AEMeasurable (Y s) P)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun s => Y s ω) (Icc a b))
    {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Icc a b) (μ : Measure ℝ) [SFinite μ] :
    AEMeasurable (fun q : Ω × ℝ => Y q.2 q.1) (P.prod (μ.restrict S)) := by
  have hFm : ∀ (n k : ℕ), AEMeasurable (Y (min b (a + (k : ℝ) / 2 ^ n))) P := by
    intro n k
    refine hY _ ⟨le_min hab ?_, min_le_left _ _⟩
    have : (0 : ℝ) ≤ (k : ℝ) / 2 ^ n := by positivity
    linarith
  choose g hgm hgae using hFm
  have hae : ∀ᵐ ω ∂P, ∀ (n k : ℕ), Y (min b (a + (k : ℝ) / 2 ^ n)) ω = g n k ω := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro k
    exact hgae n k
  have happrox : ∀ n, AEMeasurable (fun q : Ω × ℝ => Y (qn a b n q.2) q.1)
      (P.prod (μ.restrict S)) := by
    intro n
    have h1 : Measurable (fun p : Ω × ℕ => g n p.2 p.1) :=
      measurable_from_prod_countable_left (fun k => hgm n k)
    have h2 : Measurable (fun q : Ω × ℝ => (q.1, ⌈(q.2 - a) * 2 ^ n⌉₊)) := by
      refine measurable_fst.prodMk ?_
      exact Nat.measurable_ceil.comp ((measurable_snd.sub_const a).mul_const _)
    have h3 := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := μ.restrict S)).ae hae
    refine ⟨fun q => g n (⌈(q.2 - a) * 2 ^ n⌉₊) q.1, h1.comp h2, ?_⟩
    filter_upwards [h3] with q hq
    exact hq n _
  refine aemeasurable_of_tendsto_metrizable_ae' happrox ?_
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := μ.restrict S)).ae hcont
  have h2 : ∀ᵐ q ∂(P.prod (μ.restrict S)), q.2 ∈ S :=
    (Measure.quasiMeasurePreserving_snd (μ := P) (ν := μ.restrict S)).ae (ae_restrict_mem hSm)
  filter_upwards [h1, h2] with q hq1 hq2
  have hs := hS hq2
  have hcw : ContinuousWithinAt (fun s => Y s q.1) (Icc a b) q.2 := hq1 q.2 hs
  have ht : Tendsto (fun n => qn a b n q.2) atTop (𝓝[Icc a b] q.2) :=
    tendsto_nhdsWithin_iff.mpr ⟨qn_tendsto hs, Eventually.of_forall fun n => qn_mem hab n q.2⟩
  exact hcw.tendsto.comp ht

/-- Jensen/Cauchy–Schwarz for the time average, valid for every function. -/
lemma sq_avg_le (G : ℝ → ℝ) {t h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal (((1 / h) * ∫ s in t..t + h, G s) ^ 2) ≤
      ENNReal.ofReal (1 / h) * ∫⁻ s in Ioc t (t + h), ENNReal.ofReal (G s ^ 2) := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  set S := Ioc t (t + h) with hS
  have hvol : volume S = ENNReal.ofReal h := by rw [hS, Real.volume_Ioc]; congr 1; ring
  by_cases hi : IntegrableOn G S
  swap
  · rw [integral_undef hi]; simp
  by_cases hfin : ∫⁻ s in S, ENNReal.ofReal (G s ^ 2) = ∞
  · rw [hfin, ENNReal.mul_top (by simp [hh])]; exact le_top
  have hi2 : IntegrableOn (fun s => G s ^ 2) S := by
    refine ⟨hi.aestronglyMeasurable.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    have : (fun s => ‖G s ^ 2‖ₑ) = fun s => ENNReal.ofReal (G s ^ 2) := by
      funext s; rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    rw [this]; exact lt_top_iff_ne_top.mpr hfin
  rw [← ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun s => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  set A := ∫ s in S, G s with hA
  set B := ∫ s in S, G s ^ 2 with hB
  set c := A / h with hcdef
  have hpos : 0 ≤ ∫ s in S, (G s - c) ^ 2 := setIntegral_nonneg measurableSet_Ioc
    (fun s _ => sq_nonneg _)
  have hexp : ∫ s in S, (G s - c) ^ 2 = B - 2 * c * A + c ^ 2 * h := by
    have e : (fun s => (G s - c) ^ 2) = fun s => (G s ^ 2 - 2 * c * G s) + c ^ 2 := by
      funext s; ring
    have hs1 : IntegrableOn (fun s => G s ^ 2 - 2 * c * G s) S := hi2.sub (hi.const_mul _)
    have hs2 : IntegrableOn (fun s => 2 * c * G s) S := hi.const_mul _
    rw [e, integral_add hs1 (integrable_const _), integral_sub hi2 hs2, integral_const_mul,
      setIntegral_const]
    rw [Measure.real, hvol, ENNReal.toReal_ofReal hh.le, smul_eq_mul]
    ring
  rw [hexp] at hpos
  have hc : c * h = A := by rw [hcdef]; field_simp
  have : A ^ 2 / h ≤ B := by
    have e : B - 2 * c * A + c ^ 2 * h = B - A ^ 2 / h := by
      rw [← hc]; field_simp; ring
    linarith
  calc (1 / h * A) ^ 2 = (A ^ 2 / h) / h := by field_simp
    _ ≤ B / h := div_le_div_of_nonneg_right this hh.le
    _ = 1 / h * B := by ring

end S3Meas

namespace S3Meas

/-- Tonelli + Jensen: an `L²` bound for the time averages. -/
lemma L2_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → ℝ → ℝ) (Mj : ℝ → Ω → ℝ≥0∞) {t h B : ℝ} (hh : 0 < h)
    (hM : AEMeasurable (fun q : Ω × ℝ => Mj q.2 q.1) (P.prod (volume.restrict (Ioc t (t + h)))))
    (hle : ∀ ω, ∀ s ∈ Ioc t (t + h), ENNReal.ofReal (G ω s ^ 2) ≤ Mj s ω)
    (hpt : ∀ s ∈ Ioc t (t + h), ∫⁻ ω, Mj s ω ∂P ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal (((1 / h) * ∫ s in t..t + h, G ω s) ^ 2) ∂P ≤ ENNReal.ofReal B := by
  have hS : MeasurableSet (Ioc t (t + h)) := measurableSet_Ioc
  calc ∫⁻ ω, ENNReal.ofReal (((1 / h) * ∫ s in t..t + h, G ω s) ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (1 / h) * (∫⁻ s in Ioc t (t + h), Mj s ω) ∂P := by
        refine lintegral_mono fun ω => (sq_avg_le (G ω) hh).trans ?_
        exact mul_le_mul_of_nonneg_left (setLIntegral_mono' hS (fun s hs => hle ω s hs)) (zero_le)
    _ = ENNReal.ofReal (1 / h) * ∫⁻ s in Ioc t (t + h), ∫⁻ ω, Mj s ω ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_lintegral_swap (f := fun ω s => Mj s ω) hM
    _ ≤ ENNReal.ofReal (1 / h) * ∫⁻ s in Ioc t (t + h), ENNReal.ofReal B := by
        exact mul_le_mul_of_nonneg_left (setLIntegral_mono' hS hpt) (zero_le)
    _ = ENNReal.ofReal B := by
        rw [setLIntegral_const, Real.volume_Ioc, ← mul_assoc, mul_comm (ENNReal.ofReal (1 / h)),
          mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have : 1 / h * (t + h - t) = 1 := by field_simp; ring
        rw [this, ENNReal.ofReal_one, mul_one]

/-- A family bounded in `L²` is uniformly integrable. -/
lemma ui_of_L2 {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ι → Ω → ℝ) (hf : ∀ i, AEStronglyMeasurable (f i) P) {B : ℝ} (hB : 0 ≤ B)
    (h2 : ∀ i, ∫⁻ ω, ENNReal.ofReal (f i ω ^ 2) ∂P ≤ ENNReal.ofReal B) :
    UniformIntegrable f 1 P := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top hf fun ε hε => ?_
  set C : ℝ := B / ε + 1 with hC
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨⟨C, hC0.le⟩, fun i => ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm]
  have hpt : ∀ ω, ‖({ x | (⟨C, hC0.le⟩ : ℝ≥0) ≤ ‖f i x‖₊ }.indicator (f i)) ω‖ₑ ≤
      ENNReal.ofReal (1 / C) * ENNReal.ofReal (f i ω ^ 2) := by
    intro ω
    by_cases hω : ω ∈ { x | (⟨C, hC0.le⟩ : ℝ≥0) ≤ ‖f i x‖₊ }
    · rw [Set.indicator_of_mem hω, ← ENNReal.ofReal_mul (by positivity),
        Real.enorm_eq_ofReal_abs]
      apply ENNReal.ofReal_le_ofReal
      have h1 : C ≤ |f i ω| := by
        have h1' : ((⟨C, hC0.le⟩ : ℝ≥0) : ℝ) ≤ (‖f i ω‖₊ : ℝ) := hω
        simpa [coe_nnnorm, Real.norm_eq_abs] using h1'
      rw [← sq_abs (f i ω), div_mul_eq_mul_div, one_mul, le_div_iff₀ hC0]
      nlinarith [abs_nonneg (f i ω)]
    · rw [Set.indicator_of_notMem hω]; simp
  calc ∫⁻ ω, ‖({ x | (⟨C, hC0.le⟩ : ℝ≥0) ≤ ‖f i x‖₊ }.indicator (f i)) ω‖ₑ ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (1 / C) * ENNReal.ofReal (f i ω ^ 2) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (1 / C) * ∫⁻ ω, ENNReal.ofReal (f i ω ^ 2) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1 / C) * ENNReal.ofReal B := by gcongr; exact h2 i
    _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC0, hC, mul_add, mul_div_cancel₀ _ hε.ne']
        linarith

end S3Meas



open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Interval

namespace S3M

open SmoothAmbEq.Gaussian PiI S3Meas

variable {Ω : Type*} [MeasurableSpace Ω]

lemma filt_le_null' (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (t : ℝ)
    (v : ℝ≥0) : ∀ A, MeasurableSet[shiftFiltration W t v] A → NullMeasurableSet A P := by
  have h0 : shiftFiltration W t v ≤
      (show MeasurableSpace Ω from NullMeasurableSpace.instMeasurableSpace (μ := P)) := by
    unfold shiftFiltration
    refine iSup₂_le fun u _ => ?_
    rw [MeasurableSpace.comap_le_iff_le_map]
    intro B hB
    have hae : AEMeasurable (shiftBM W t u) P := by
      unfold shiftBM
      exact (hW.aemeasurable _).sub (hW.aemeasurable _)
    exact hae.nullMeasurable hB
  intro A hA
  exact h0 A hA

lemma aem_slice (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (t : ℝ) (v : ℝ≥0)
    {f : Ω → ℝ} (hf : AEStronglyMeasurable[shiftFiltration W t v] f P) : AEMeasurable f P := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hgn : NullMeasurable g P := fun B hB => filt_le_null' P W hW t v _ (hg.measurable hB)
  exact hgn.aemeasurable.congr hfg.symm

lemma betaZ_aem' {M : Model} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (z t β s : ℝ) : AEMeasurable (fun ω => betaZ M W z t β s ω) P := by
  have h1 := hW.aemeasurable s.toNNReal
  have h2 := hW.aemeasurable t.toNNReal
  unfold betaZ
  fun_prop

/-! ## Clamping to `[0, T]` -/

noncomputable def cl (T s : ℝ) : ℝ := max 0 (min s T)

lemma cl_cont (T : ℝ) : Continuous (cl T) := by unfold cl; fun_prop

lemma cl_mem {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : cl T s ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

lemma cl_eq {T s : ℝ} (hs : s ∈ Icc 0 T) : cl T s = s := by
  unfold cl; rw [min_eq_left hs.2, max_eq_right hs.1]

lemma meas_cl {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    Measurable (fun s => f (cl T s)) :=
  (hf.comp_continuous (cl_cont T) (cl_mem hT)).measurable

/-- the generator in closed form, with clamped coefficients -/
noncomputable def Phi (M : Model) (c : Coeffs) (π : Strategy) (z : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  gz M c z (cl M.T q.1) q.2.1 q.2.2 * (π q.1 q.2.1 q.2.2 - piStar M c (cl M.T q.1) 0 q.2.2)
    * LL M c z (cl M.T q.1) (π q.1 q.2.1 q.2.2) q.2.2

lemma phi_gen_meas (f1 f2 f3 f4 f5 f6 fA fZ fE : ℝ → ℝ) (h1 : Measurable f1)
    (h2 : Measurable f2) (h3 : Measurable f3) (h4 : Measurable f4) (h5 : Measurable f5)
    (h6 : Measurable f6) (hA : Measurable fA) (hZ : Measurable fZ) (hE : Measurable fE)
    (π : Strategy) (hπ : Measurable (fun q : ℝ × ℝ × ℝ => π q.1 q.2.1 q.2.2)) (k r σ z : ℝ) :
    Measurable (fun q : ℝ × ℝ × ℝ =>
      (-(1 / k) * Real.exp (-k * fE q.1 * q.2.1 + (1 / 2 * f1 q.1 * q.2.2 ^ 2
        + f2 q.1 * q.2.2 * z + 1 / 2 * f3 q.1 * z ^ 2 + f4 q.1 * q.2.2 + f5 q.1 * z + f6 q.1)))
      * (π q.1 q.2.1 q.2.2 - fA q.1 * (q.2.2 - r))
      * (-k * fE q.1 * (z - r) - k * fE q.1 * fZ q.1 * (f1 q.1 * q.2.2 + f2 q.1 * z + f4 q.1)
        + 1 / 2 * σ ^ 2 * k ^ 2 * fE q.1 ^ 2 * (π q.1 q.2.1 q.2.2 + fA q.1 * (q.2.2 - r)))) := by
  fun_prop

lemma Phi_meas {M : Model} {c : Coeffs} (hc : SolvesODE510 M c) (π : Strategy)
    (hπ : Measurable (fun q : ℝ × ℝ × ℝ => π q.1 q.2.1 q.2.2)) (z : ℝ) :
    Measurable (Phi M c π z) := by
  have hT : 0 ≤ M.T := M.hT.le
  have hAA := (c1_AA hc).cont
  have hζ := (c1_zeta M).cont
  obtain ⟨-, k1, k2, k3, k4, k5, k6, -⟩ := hc
  have := phi_gen_meas _ _ _ _ _ _ _ _ _
    (meas_cl hT (fun s hs => (k1 s hs).continuousWithinAt))
    (meas_cl hT (fun s hs => (k2 s hs).continuousWithinAt))
    (meas_cl hT (fun s hs => (k3 s hs).continuousWithinAt))
    (meas_cl hT (fun s hs => (k4 s hs).continuousWithinAt))
    (meas_cl hT (fun s hs => (k5 s hs).continuousWithinAt))
    (meas_cl hT (fun s hs => (k6 s hs).continuousWithinAt))
    (meas_cl hT hAA) (meas_cl hT hζ)
    (meas_cl hT (f := fun s => Real.exp (M.r * (M.T - s))) (by fun_prop))
    π hπ M.k M.r M.σ z
  exact this

/-! ## The majorant -/

/-- the pointwise majorant of `(𝒜^{z,π} g^z)²` -/
noncomputable def Mj (M : Model) (W : ℝ≥0 → Ω → ℝ) (π : Strategy) (z t β Kc δ C : ℝ) (N : ℕ)
    (X : ℝ → Ω → ℝ) (s : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Kc * (1 + Real.exp (-δ * M.k * Real.exp (M.r * (M.T - s)) * X s ω)
    + Real.exp (C * betaZ M W z t β s ω ^ 2) + |π s (X s ω) (betaZ M W z t β s ω)| ^ N))

lemma per_time (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ)
    (hW : IsBrownianReal W P) (π : Strategy)
    (hπm : Measurable (fun q : ℝ × ℝ × ℝ => π q.1 q.2.1 q.2.2)) {M : Model} {z t β : ℝ}
    {X : ℝ → Ω → ℝ} {s : ℝ} (hXs : AEMeasurable (X s) P) {Kc δ C a1 a2 a3 : ℝ} (N : ℕ)
    (hKc : 0 ≤ Kc) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (e1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (-δ * M.k * Real.exp (M.r * (M.T - s)) * X s ω)) ∂P
      ≤ ENNReal.ofReal a1)
    (e2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (C * betaZ M W z t β s ω ^ 2)) ∂P ≤ ENNReal.ofReal a2)
    (e3 : ∫⁻ ω, ENNReal.ofReal (|π s (X s ω) (betaZ M W z t β s ω)| ^ N) ∂P
      ≤ ENNReal.ofReal a3) :
    ∫⁻ ω, Mj M W π z t β Kc δ C N X s ω ∂P ≤ ENNReal.ofReal (Kc * (1 + a1 + a2 + a3)) := by
  have hβs := betaZ_aem' (M := M) hW z t β s
  have hπs : AEMeasurable (fun ω => π s (X s ω) (betaZ M W z t β s ω)) P :=
    hπm.comp_aemeasurable (aemeasurable_const.prodMk (hXs.prodMk hβs))
  have hpt : ∀ ω, Mj M W π z t β Kc δ C N X s ω = ENNReal.ofReal Kc *
      (1 + ENNReal.ofReal (Real.exp (-δ * M.k * Real.exp (M.r * (M.T - s)) * X s ω))
        + ENNReal.ofReal (Real.exp (C * betaZ M W z t β s ω ^ 2))
        + ENNReal.ofReal (|π s (X s ω) (betaZ M W z t β s ω)| ^ N)) := by
    intro ω; unfold Mj
    rw [ENNReal.ofReal_mul hKc, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one]
  rw [lintegral_congr (fun ω => hpt ω), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_right' _ (by fun_prop), lintegral_add_right' _ (by fun_prop),
    lintegral_add_right' _ (by fun_prop), lintegral_const, measure_univ, mul_one]
  calc ENNReal.ofReal Kc * (1 + ∫⁻ ω, ENNReal.ofReal
          (Real.exp (-δ * M.k * Real.exp (M.r * (M.T - s)) * X s ω)) ∂P
        + ∫⁻ ω, ENNReal.ofReal (Real.exp (C * betaZ M W z t β s ω ^ 2)) ∂P
        + ∫⁻ ω, ENNReal.ofReal (|π s (X s ω) (betaZ M W z t β s ω)| ^ N) ∂P)
      ≤ ENNReal.ofReal Kc * (1 + ENNReal.ofReal a1 + ENNReal.ofReal a2 + ENNReal.ofReal a3) := by
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul hKc, ENNReal.ofReal_add (by positivity) ha3,
          ENNReal.ofReal_add (by positivity) ha2, ENNReal.ofReal_add zero_le_one ha1,
          ENNReal.ofReal_one]

lemma G_le_Mj {M : Model} {c : Coeffs} (hc : SolvesODE510 M c) (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) {K : ℝ} (hK : 1 ≤ K)
    (hKb : ∀ s ∈ Icc 0 M.T, |c.m₁ s| ≤ K ∧ |c.m₂ s| ≤ K ∧ |c.m₃ s| ≤ K ∧
      |c.m₄ s| ≤ K ∧ |c.m₅ s| ≤ K ∧ |c.m₆ s| ≤ K ∧ |AA M c s| ≤ K ∧ |M.ζ s| ≤ K ∧
      |Real.exp (M.r * (M.T - s))| ≤ K)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 2 * (1 + 1 / (m : ℝ)) ≤ δ) (π : Strategy)
    (z t β : ℝ) (X : ℝ → Ω → ℝ) {s : ℝ} (hs : s ∈ Icc 0 M.T) (ω : Ω) :
    ENNReal.ofReal ((gen M z (π s (X s ω) (betaZ M W z t β s ω)) (gz M c z) s (X s ω)
      (betaZ M W z t β s ω)) ^ 2) ≤ Mj M W π z t β (Kz M K z m) δ (c2 K m) (8 * (m + 1)) X s ω := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hKb s hs
  rw [gen_eq hc P W hW _ _ hs]
  unfold Mj
  apply ENNReal.ofReal_le_ofReal
  have := gen_pt_le hK h1 h2 h3 h4 h5 h6 h7 h8 h9 hm hδ z (π s (X s ω) (betaZ M W z t β s ω))
    (X s ω) (betaZ M W z t β s ω)
  rwa [(show Even (8 * (m + 1)) from ⟨4 * (m + 1), by ring⟩).pow_abs]

lemma choose_m {δ : ℝ} (hδ : 2 < δ) : ∃ m : ℕ, 1 ≤ m ∧ 2 * (1 + 1 / (m : ℝ)) ≤ δ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / (δ - 2))
  refine ⟨m + 1, by omega, ?_⟩
  have hd : 0 < δ - 2 := by linarith
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h1 : 2 / (δ - 2) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : 2 / ((m + 1 : ℕ) : ℝ) < δ - 2 := by
    rw [div_lt_iff₀ hd] at h1
    rw [div_lt_iff₀ hm1]; linarith
  have : 2 * (1 + 1 / ((m + 1 : ℕ) : ℝ)) = 2 + 2 / ((m + 1 : ℕ) : ℝ) := by ring
  linarith

/-- **Appendix G, Step 3** for Borel-measurable feedback strategies. -/
theorem step3_meas (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (π : Strategy)
    (hπm : Measurable (fun q : ℝ × ℝ × ℝ => π q.1 q.2.1 q.2.2)) (hπ : AdmissibleII M P W π)
    (t : ℝ) (ht : t ∈ Ico 0 M.T) (x β : ℝ) :
    ∃ tt ∈ Ioo t M.T, ∀ z : ℝ, ∀ X : ℝ → Ω → ℝ, IsInsideWealth M P W π z t x β X →
      UniformIntegrable
        (fun h : Ioo (0 : ℝ) (tt - t) => fun ω => (1 / (h : ℝ)) *
          ∫ s in t..t + h, gen M z (π s (X s ω) (betaZ M W z t β s ω)) (gz M c z) s (X s ω)
            (betaZ M W z t β s ω))
        1 P := by
  obtain ⟨K, hK1, hKb⟩ := coef_bound hc
  obtain ⟨δ, hδ2, tt1, htt1, C1, hC1, h54⟩ := hπ t ht x β 1 one_pos 3 (by norm_num)
  obtain ⟨m, hm1, hmδ⟩ := choose_m hδ2
  obtain ⟨δ', -, tt2, htt2, C2, hC2, h55⟩ :=
    hπ t ht x β 1 one_pos ((8 * (m + 1) : ℕ) : ℝ) (by push_cast; linarith [(by exact_mod_cast hm1 : (1 : ℝ) ≤ m)])
  have hc2 : 0 < c2 K m := by unfold c2; positivity
  obtain ⟨h₁, hh₁, hC1'⟩ := lemma_C_1 M (c2 K m) hc2 1 one_pos
  set tt := min (min tt1 tt2) (t + h₁ / 2) with htt
  have htt_gt : t < tt := lt_min (lt_min htt1.1 htt2.1) (by linarith)
  have htt_lt : tt < M.T := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt htt1.2)
  refine ⟨tt, ⟨htt_gt, htt_lt⟩, ?_⟩
  intro z X hX
  set N := 8 * (m + 1) with hN
  set Kc := Kz M K z m with hKc
  have hKc0 : 0 ≤ Kc := Kz_nonneg M z m
  set a1 := C1 * Real.exp (1 * z ^ 2) with ha1
  set a2 := Real.sqrt 2 * Real.exp (1 * z ^ 2 + 3 * c2 K m * M.σ₀ ^ 4 * (M.ζ M.T ^ 2)⁻¹ * β ^ 2)
    with ha2
  set a3 := C2 * Real.exp (1 * z ^ 2) with ha3
  have ha10 : 0 ≤ a1 := by positivity
  have ha20 : 0 ≤ a2 := by positivity
  have ha30 : 0 ≤ a3 := by positivity
  set B := Kc * (1 + a1 + a2 + a3) with hB
  have hB0 : 0 ≤ B := by positivity
  have hX1 := hX.1
  have hXa : ∀ s ∈ Icc t M.T, AEMeasurable (X s) P :=
    fun s hs => aem_slice P W hW t _ (hX1 s hs)
  -- the per-time bound
  have hpt : ∀ s ∈ Ico t tt, ∫⁻ ω, Mj M W π z t β Kc δ (c2 K m) N X s ω ∂P ≤ ENNReal.ofReal B := by
    intro s hs
    have hs1 : s ∈ Icc t tt1 := ⟨hs.1, (hs.2.le.trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
    have hs2 : s ∈ Icc t tt2 := ⟨hs.1, (hs.2.le.trans ((min_le_left _ _).trans (min_le_right _ _)))⟩
    have hsT : s ∈ Icc t M.T := ⟨hs.1, (hs.2.trans htt_lt).le⟩
    have hs3 : s ∈ Ico t (min (t + h₁) M.T) := by
      refine ⟨hs.1, lt_min ?_ (hs.2.trans htt_lt)⟩
      have : tt ≤ t + h₁ / 2 := min_le_right _ _
      linarith [hs.2]
    have e1 := (h54 z X hX s hs1).1
    have e3 := (h55 z X hX s hs2).2
    have e2 := (hC1' P W hW t ht β z).2 s hs3
    refine per_time P W hW π hπm (hXa s hsT) N hKc0 ha10 ha20 ha30 e1 e2 ?_
    have : ∀ ω, ENNReal.ofReal (|π s (X s ω) (betaZ M W z t β s ω)| ^ N) =
        ENNReal.ofReal (|π s (X s ω) (betaZ M W z t β s ω)| ^ ((N : ℕ) : ℝ)) := by
      intro ω; rw [Real.rpow_natCast]
    rw [lintegral_congr this]; exact e3
  have hXc := hX.2.1
  have hβc : ∀ᵐ ω ∂P, ContinuousOn (fun s => betaZ M W z t β s ω) (Icc t M.T) := by
    filter_upwards [hW.cont] with ω hω
    exact (betaZ_cont (M := M) W z t β ω hω).mono (Icc_subset_Icc_left ht.1)
  have hβa : ∀ s ∈ Icc t M.T, AEMeasurable (fun ω => betaZ M W z t β s ω) P :=
    fun s _ => betaZ_aem' hW z t β s
  have hΨ : Measurable (fun q : ℝ × ℝ × ℝ => ENNReal.ofReal (Kc * (1 +
      Real.exp (-δ * M.k * Real.exp (M.r * (M.T - q.1)) * q.2.1) + Real.exp (c2 K m * q.2.2 ^ 2)
      + |π q.1 q.2.1 q.2.2| ^ N))) := by fun_prop
  have key : ∀ h : ℝ, 0 < h → h < tt - t →
      AEStronglyMeasurable (fun ω => (1 / h) *
          ∫ s in t..t + h, gen M z (π s (X s ω) (betaZ M W z t β s ω)) (gz M c z) s (X s ω)
            (betaZ M W z t β s ω)) P ∧
      ∫⁻ ω, ENNReal.ofReal (((1 / h) *
          ∫ s in t..t + h, gen M z (π s (X s ω) (betaZ M W z t β s ω)) (gz M c z) s (X s ω)
            (betaZ M W z t β s ω)) ^ 2) ∂P ≤ ENNReal.ofReal B := by
    intro h hh0 hh1
    have hS : Ioc t (t + h) ⊆ Icc t M.T := fun s hs => ⟨hs.1.le, by linarith [hs.2]⟩
    have hS' : ∀ s ∈ Ioc t (t + h), s ∈ Icc 0 M.T := fun s hs => ⟨ht.1.trans hs.1.le, (hS hs).2⟩
    have hXj := joint_aem P X ht.2.le hXa hXc measurableSet_Ioc hS volume
    have hβj := joint_aem P (fun s ω => betaZ M W z t β s ω) ht.2.le hβa hβc
      measurableSet_Ioc hS volume
    have htrip : AEMeasurable (fun q : Ω × ℝ => (q.2, X q.2 q.1, betaZ M W z t β q.2 q.1))
        (P.prod (volume.restrict (Ioc t (t + h)))) :=
      measurable_snd.aemeasurable.prodMk (hXj.prodMk hβj)
    have hsnd := (Measure.quasiMeasurePreserving_snd (μ := P)
      (ν := volume.restrict (Ioc t (t + h)))).ae (ae_restrict_mem measurableSet_Ioc)
    refine ⟨?_, ?_⟩
    · have hG : AEStronglyMeasurable (fun q : Ω × ℝ => gen M z (π q.2 (X q.2 q.1)
          (betaZ M W z t β q.2 q.1)) (gz M c z) q.2 (X q.2 q.1) (betaZ M W z t β q.2 q.1))
          (P.prod (volume.restrict (Ioc t (t + h)))) := by
        refine ((Phi_meas hc π hπm z).comp_aemeasurable htrip).aestronglyMeasurable.congr ?_
        filter_upwards [hsnd] with q hq
        have hs0 := hS' q.2 hq
        simp only [Function.comp, Phi, cl_eq hs0]
        rw [gen_eq hc P W hW _ _ hs0]
      refine (hG.integral_prod_right'.const_mul (1 / h)).congr (Eventually.of_forall fun ω => ?_)
      simp only
      rw [intervalIntegral.integral_of_le (by linarith)]
    · have hMj : AEMeasurable (fun q : Ω × ℝ => Mj M W π z t β Kc δ (c2 K m) N X q.2 q.1)
          (P.prod (volume.restrict (Ioc t (t + h)))) := by
        have := hΨ.comp_aemeasurable htrip
        unfold Mj; exact this
      refine L2_bound P (fun ω s => gen M z (π s (X s ω) (betaZ M W z t β s ω)) (gz M c z) s
          (X s ω) (betaZ M W z t β s ω)) (fun s ω => Mj M W π z t β Kc δ (c2 K m) N X s ω) hh0
          hMj ?_ ?_
      · intro ω s hs
        exact G_le_Mj hc P W hW hK1 hKb hm1 hmδ π z t β X (hS' s hs) ω
      · intro s hs
        exact hpt s ⟨hs.1.le, by linarith [hs.2]⟩
  exact ui_of_L2 P _ (fun i => (key i.1 i.2.1 i.2.2).1) hB0 (fun i => (key i.1 i.2.1 i.2.2).2)

end S3M



open MeasureTheory Set Filter

namespace S2B

open SmoothAmbEq.Gaussian PiI S3M

lemma m3_nonpos {M : Model} {a : ℝ} (ha : IsAlphaStar M a) (hα : a < M.α) {c : Coeffs}
    (hc : SolvesODE510 M c) : ∀ s ∈ Icc 0 M.T, c.m₃ s ≤ 0 := by
  obtain ⟨h0, -, h2, h3, -, -, -, -, hm2, hm3, -⟩ := hc
  have h516 : SolvesODE516 M c.m₂ c.m₃ := ⟨h0, h2, h3, hm2, hm3⟩
  intro s hs
  rcases eq_or_lt_of_le hs.2 with h | h
  · rw [h, hm3]
  · exact (proposition_5_4_bounds M a ha hα c.m₂ c.m₃ h516 s ⟨hs.1, h⟩).2.2.1.le

lemma amgm_eps {ε K u v : ℝ} (hε : 0 < ε) : K * |u| * |v| ≤ ε / 4 * v ^ 2 + K ^ 2 * u ^ 2 / ε := by
  have key : (ε * |v| - 2 * K * |u|) ^ 2 / (4 * ε) =
      ε / 4 * v ^ 2 + K ^ 2 * u ^ 2 / ε - K * |u| * |v| := by
    rw [show v ^ 2 = |v| ^ 2 from (sq_abs v).symm, show u ^ 2 = |u| ^ 2 from (sq_abs u).symm]
    field_simp; ring
  have : 0 ≤ (ε * |v| - 2 * K * |u|) ^ 2 / (4 * ε) := by positivity
  linarith

/-- `f^z(s, b) ≤ (ε/2) z² + B b² + A` when `m₃(s) ≤ 0`. -/
lemma fz_eps {c : Coeffs} {K ε s : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (h1 : |c.m₁ s| ≤ K)
    (h2 : |c.m₂ s| ≤ K) (h4 : |c.m₄ s| ≤ K) (h5 : |c.m₅ s| ≤ K) (h6 : |c.m₆ s| ≤ K)
    (h3n : c.m₃ s ≤ 0) (z b : ℝ) :
    fz c z s b ≤ ε / 2 * z ^ 2 + (3 / 2 * K + K ^ 2 / ε) * b ^ 2 + (2 * K + K ^ 2 / ε) := by
  unfold fz
  have t1 : 1 / 2 * c.m₁ s * b ^ 2 ≤ 1 / 2 * K * b ^ 2 := by
    have := (le_abs_self _).trans h1
    have := sq_nonneg b
    nlinarith
  have t2 : c.m₂ s * b * z ≤ ε / 4 * z ^ 2 + K ^ 2 * b ^ 2 / ε := by
    have e1 : c.m₂ s * b * z ≤ |c.m₂ s| * |b| * |z| := by
      rw [← abs_mul, ← abs_mul]; exact le_abs_self _
    have e2 : |c.m₂ s| * |b| * |z| ≤ K * |b| * |z| := by
      gcongr
    exact e1.trans (e2.trans (amgm_eps hε))
  have t3 : 1 / 2 * c.m₃ s * z ^ 2 ≤ 0 := by
    have := sq_nonneg z; nlinarith
  have t4 : c.m₄ s * b ≤ K + K * b ^ 2 := by
    have e1 : c.m₄ s * b ≤ |c.m₄ s| * |b| := by rw [← abs_mul]; exact le_abs_self _
    have e2 : |b| ≤ 1 + b ^ 2 := by nlinarith [sq_nonneg (|b| - 1), sq_abs b, abs_nonneg b]
    have e3 : |c.m₄ s| * |b| ≤ K * (1 + b ^ 2) :=
      mul_le_mul h4 e2 (abs_nonneg _) hK
    linarith
  have t5 : c.m₅ s * z ≤ ε / 4 * z ^ 2 + K ^ 2 / ε := by
    have e1 : c.m₅ s * z ≤ |c.m₅ s| * |z| := by rw [← abs_mul]; exact le_abs_self _
    have e2 : |c.m₅ s| * |z| ≤ K * |(1 : ℝ)| * |z| := by rw [abs_one, mul_one]; gcongr
    have := amgm_eps (K := K) (u := 1) (v := z) hε
    simp only [abs_one, mul_one, one_pow] at this e2
    linarith
  have t6 : c.m₆ s ≤ K := (le_abs_self _).trans h6
  have e : K ^ 2 * b ^ 2 / ε = K ^ 2 / ε * b ^ 2 := by ring
  linarith

lemma one_add_sq_le {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    1 + z ^ 2 ≤ (1 + 2 / ε) * Real.exp (ε / 2 * z ^ 2) := by
  have h1 : 1 + z ^ 2 ≤ (1 + 2 / ε) * (1 + ε / 2 * z ^ 2) := by
    have : (1 + 2 / ε) * (1 + ε / 2 * z ^ 2) = 1 + z ^ 2 + 2 / ε + ε / 2 * z ^ 2 := by
      field_simp; ring
    rw [this]
    have : 0 ≤ 2 / ε := by positivity
    have : 0 ≤ ε / 2 * z ^ 2 := by positivity
    linarith
  calc 1 + z ^ 2 ≤ (1 + 2 / ε) * (1 + ε / 2 * z ^ 2) := h1
    _ ≤ _ := by
        gcongr
        have := Real.add_one_le_exp (ε / 2 * z ^ 2); linarith

lemma abs_le_1sq (y : ℝ) : |y| ≤ 1 + y ^ 2 := by
  have := sq_nonneg (|y| - 1); rw [sub_sq, sq_abs] at this; nlinarith [sq_nonneg y]

lemma lin3 {m1 m2 m4 K : ℝ} (hK0 : 0 ≤ K) (h1 : |m1| ≤ K) (h2 : |m2| ≤ K) (h4 : |m4| ≤ K)
    (b z : ℝ) : |m1 * b + m2 * z + m4| ≤ K * (3 * ((1 + b ^ 2) * (1 + z ^ 2))) := by
  have e0 : |m1 * b + m2 * z + m4| ≤ |m1| * |b| + |m2| * |z| + |m4| := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
    rw [abs_mul, abs_mul]
  have hb2 : 1 + b ^ 2 ≤ (1 + b ^ 2) * (1 + z ^ 2) :=
    le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg z])
  have hz2 : 1 + z ^ 2 ≤ (1 + b ^ 2) * (1 + z ^ 2) :=
    le_mul_of_one_le_left (by positivity) (by linarith [sq_nonneg b])
  have h11 : (1 : ℝ) ≤ (1 + b ^ 2) * (1 + z ^ 2) :=
    (show (1 : ℝ) ≤ 1 + b ^ 2 by linarith [sq_nonneg b]).trans hb2
  have f1 := mul_le_mul h1 ((abs_le_1sq b).trans hb2) (abs_nonneg _) hK0
  have f2 := mul_le_mul h2 ((abs_le_1sq z).trans hz2) (abs_nonneg _) hK0
  have f3 : |m4| ≤ K * ((1 + b ^ 2) * (1 + z ^ 2)) :=
    h4.trans (le_mul_of_one_le_right hK0 h11)
  linarith

/-- **Appendix G, Step 2, growth bounds.** -/
theorem step2_bounds {M : Model} {a : ℝ} (ha : IsAlphaStar M a) (hα : a < M.α) {c : Coeffs}
    (hc : SolvesODE510 M c) :
    ∀ ε > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ z : ℝ, ∀ s ∈ Icc 0 M.T, ∀ x b : ℝ,
      |gz M c z s x b| ≤
          C₁ * Real.exp (-M.k * Real.exp (M.r * (M.T - s)) * x + C₂ * b ^ 2 + ε * z ^ 2) ∧
      |deriv (fun y => gz M c z s y b) x| ≤
          C₁ * Real.exp (-M.k * Real.exp (M.r * (M.T - s)) * x + C₂ * b ^ 2 + ε * z ^ 2) ∧
      |deriv (fun b' => gz M c z s x b') b * M.ζ s| ≤
          C₁ * Real.exp (-M.k * Real.exp (M.r * (M.T - s)) * x + C₂ * b ^ 2 + ε * z ^ 2) := by
  intro ε hε
  have hk := M.hk
  obtain ⟨K, hK1, hKb⟩ := coef_bound hc
  have hK0 : 0 ≤ K := by linarith
  have hm3 := m3_nonpos ha hα hc
  set A := 2 * K + K ^ 2 / ε with hA
  set B := 3 / 2 * K + K ^ 2 / ε with hB
  set L := 1 + 2 / ε with hL
  have hL0 : 0 < L := by positivity
  refine ⟨Real.exp A * (1 / M.k + K + 3 * K ^ 2 * L / M.k), by positivity, B + 1, by positivity,
    fun z s hs x b => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hKb s hs
  set E := Real.exp (M.r * (M.T - s)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hEK : E ≤ K := (le_abs_self E).trans h9
  set R := Real.exp (-M.k * E * x + (B + 1) * b ^ 2 + ε * z ^ 2) with hR
  have hR0 : 0 < R := Real.exp_pos _
  have hf := fz_eps hK0 hε h1 h2 h4 h5 h6 (hm3 s hs) z b
  rw [← hB, ← hA] at hf
  have hgz : |gz M c z s x b| = 1 / M.k * Real.exp (-M.k * E * x + fz c z s b) := by
    unfold gz
    rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
  set G0 := Real.exp (-M.k * E * x + B * b ^ 2 + ε / 2 * z ^ 2) with hG0
  have hG : |gz M c z s x b| ≤ 1 / M.k * Real.exp A * G0 := by
    have : Real.exp (-M.k * E * x + fz c z s b) ≤ Real.exp A * G0 := by
      rw [hG0, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    rw [hgz, mul_assoc (1 / M.k) (Real.exp A)]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hG0R : G0 ≤ R := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg b, mul_nonneg hε.le (sq_nonneg z)]
  have hG0R' : G0 * Real.exp (b ^ 2) * Real.exp (ε / 2 * z ^ 2) = R := by
    rw [hG0, hR, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have heA := Real.exp_pos A
  have hC : Real.exp A * (1 / M.k + K + 3 * K ^ 2 * L / M.k) * R =
      1 / M.k * Real.exp A * R + K * Real.exp A * R + 3 * K ^ 2 * L / M.k * Real.exp A * R := by
    ring
  have hp1 : 0 ≤ 1 / M.k * Real.exp A * R := by positivity
  have hp2 : 0 ≤ K * Real.exp A * R := by positivity
  have hp3 : 0 ≤ 3 * K ^ 2 * L / M.k * Real.exp A * R := by positivity
  -- derivatives
  have dx : HasDerivAt (fun y => gz M c z s y b) (gz M c z s x b * (-M.k * E)) x := by
    have := ((((hasDerivAt_id' x).const_mul (-M.k * E)).add_const (fz c z s b)).exp).const_mul
      (-(1 / M.k))
    refine this.congr_deriv ?_
    simp only [gz, hE]; ring
  have dfz : HasDerivAt (fun b => fz c z s b) (c.m₁ s * b + c.m₂ s * z + c.m₄ s) b := by
    have := ((((((hasDerivAt_pow 2 b).const_mul (1 / 2 * c.m₁ s)).add
      (((hasDerivAt_id' b).const_mul (c.m₂ s)).mul_const z)).add_const
      (1 / 2 * c.m₃ s * z ^ 2)).add ((hasDerivAt_id' b).const_mul (c.m₄ s))).add_const
      (c.m₅ s * z)).add_const (c.m₆ s)
    refine this.congr_deriv ?_
    push_cast; ring
  have db : HasDerivAt (fun b => gz M c z s x b)
      (gz M c z s x b * (c.m₁ s * b + c.m₂ s * z + c.m₄ s)) b := by
    have := (((dfz.const_add (-M.k * E * x)).exp).const_mul (-(1 / M.k)))
    refine this.congr_deriv ?_
    simp only [gz, hE]; ring
  refine ⟨?_, ?_, ?_⟩
  · calc |gz M c z s x b| ≤ 1 / M.k * Real.exp A * G0 := hG
      _ ≤ 1 / M.k * Real.exp A * R := by gcongr
      _ ≤ _ := by rw [hC]; linarith
  · rw [dx.deriv, abs_mul, abs_mul, abs_neg, abs_of_pos hk, abs_of_pos hE0]
    calc |gz M c z s x b| * (M.k * E) ≤ (1 / M.k * Real.exp A * G0) * (M.k * K) := by
          gcongr
      _ = K * Real.exp A * G0 := by field_simp
      _ ≤ K * Real.exp A * R := by gcongr
      _ ≤ _ := by rw [hC]; linarith
  · rw [db.deriv, abs_mul, abs_mul]
    have hlin := lin3 hK0 h1 h2 h4 b z
    have hprod : (1 + b ^ 2) * (1 + z ^ 2) ≤ Real.exp (b ^ 2) * (L * Real.exp (ε / 2 * z ^ 2)) := by
      have e1 : 1 + b ^ 2 ≤ Real.exp (b ^ 2) := by have := Real.add_one_le_exp (b ^ 2); linarith
      exact mul_le_mul e1 (one_add_sq_le hε z) (by positivity) (Real.exp_pos _).le
    calc |gz M c z s x b| * |c.m₁ s * b + c.m₂ s * z + c.m₄ s| * |M.ζ s|
        ≤ (1 / M.k * Real.exp A * G0) * (K * (3 * (Real.exp (b ^ 2) *
            (L * Real.exp (ε / 2 * z ^ 2))))) * K := by
          gcongr
          exact hlin.trans (by gcongr)
      _ = 3 * K ^ 2 * L / M.k * Real.exp A * (G0 * Real.exp (b ^ 2) * Real.exp (ε / 2 * z ^ 2)) := by
          ring
      _ = 3 * K ^ 2 * L / M.k * Real.exp A * R := by rw [hG0R']
      _ ≤ _ := by rw [hC]; linarith

end S2B



open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Interval

namespace S3M

open SmoothAmbEq.Gaussian PiI

/-- the constant of the generalized pointwise bound -/
noncomputable def Kzg (M : Model) (K z Fz : ℝ) (m : ℕ) : ℝ :=
  16 * (A1 M K * A2 M K) ^ 2 * (1 / M.k) ^ 2 * (1 + z ^ 2) ^ 2 * Real.exp (2 * Fz)
    * (3 ^ (2 * (m + 1)) * (2 + ((2 * (m + 1)).factorial : ℝ)))

/-- the Gaussian exponent of the generalized pointwise bound -/
noncomputable def c2g (Bc : ℝ) (m : ℕ) : ℝ := 2 * (2 * Bc * ((m : ℝ) + 1)) + 1

lemma Kzg_nonneg (M : Model) {K : ℝ} (z Fz : ℝ) (m : ℕ) : 0 ≤ Kzg M K z Fz m := by
  unfold Kzg; positivity

lemma gen_pt_gen {M : Model} {c : Coeffs} {K s : ℝ} (hK : 1 ≤ K) {Fz Bc : ℝ} (hBc : 0 ≤ Bc)
    (h1 : |c.m₁ s| ≤ K)
    (h2 : |c.m₂ s| ≤ K) (h3 : |c.m₃ s| ≤ K) (h4 : |c.m₄ s| ≤ K) (h5 : |c.m₅ s| ≤ K)
    (h6 : |c.m₆ s| ≤ K) (h7 : |AA M c s| ≤ K) (h8 : |M.ζ s| ≤ K)
    (h9 : |Real.exp (M.r * (M.T - s))| ≤ K) {m : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    (hδ : 2 * (1 + 1 / (m : ℝ)) ≤ δ) (z p x b : ℝ)
    (hfz : fz c z s b ≤ Fz + Bc * b ^ 2) :
    (gz M c z s x b * (p - piStar M c s 0 b) * LL M c z s p b) ^ 2 ≤
      Kzg M K z Fz m * (1 + Real.exp (-δ * M.k * Real.exp (M.r * (M.T - s)) * x)
        + Real.exp (c2g Bc m * b ^ 2) + p ^ (8 * (m + 1))) := by
  have hk := M.hk
  have hK0 : 0 ≤ K := by linarith
  set E := Real.exp (M.r * (M.T - s)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set u : ℝ := 1 + |z| + |b| + |p| with hu
  have hu1 : 1 ≤ u := by
    have := abs_nonneg z; have := abs_nonneg b; have := abs_nonneg p; linarith
  have hzu : |z| ≤ u := by have := abs_nonneg b; have := abs_nonneg p; linarith
  have hbu : |b| ≤ u := by have := abs_nonneg z; have := abs_nonneg p; linarith
  have hpu : |p| ≤ u := by have := abs_nonneg z; have := abs_nonneg b; linarith
  have hr0 := abs_nonneg M.r
  -- `π*`
  have hpi : |piStar M c s 0 b| ≤ K * |b| + K * |M.r| := by
    rw [piStar_eq, abs_mul]
    calc |AA M c s| * |b - M.r| ≤ K * (|b| + |M.r|) :=
          mul_le_mul h7 (abs_sub _ _) (abs_nonneg _) hK0
      _ = _ := by ring
  have hpiu : |piStar M c s 0 b| ≤ (K + K * |M.r|) * u := by
    nlinarith [mul_le_mul_of_nonneg_left hbu hK0, mul_le_mul_of_nonneg_left hu1
      (mul_nonneg hK0 hr0)]
  have hd : |p - piStar M c s 0 b| ≤ A1 M K * u := by
    unfold A1
    calc |p - piStar M c s 0 b| ≤ |p| + |piStar M c s 0 b| := abs_sub _ _
      _ ≤ u + (K + K * |M.r|) * u := add_le_add hpu hpiu
      _ = _ := by ring
  have hpq : |p + piStar M c s 0 b| ≤ A1 M K * u := by
    unfold A1
    calc |p + piStar M c s 0 b| ≤ |p| + |piStar M c s 0 b| := abs_add_le _ _
      _ ≤ u + (K + K * |M.r|) * u := add_le_add hpu hpiu
      _ = _ := by ring
  -- `L`
  have hEK : E ≤ K := (le_abs_self E).trans h9
  have hlin : |c.m₁ s * b + c.m₂ s * z + c.m₄ s| ≤ K * u := by
    calc |c.m₁ s * b + c.m₂ s * z + c.m₄ s| ≤ |c.m₁ s| * |b| + |c.m₂ s| * |z| + |c.m₄ s| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
          rw [abs_mul, abs_mul]
      _ ≤ K * u := by
          have e1 := mul_le_mul_of_nonneg_right h1 (abs_nonneg b)
          have e2 := mul_le_mul_of_nonneg_right h2 (abs_nonneg z)
          have : |b| + |z| + 1 ≤ u := by linarith [abs_nonneg p]
          have e4 := mul_le_mul_of_nonneg_left this hK0
          nlinarith
  have hT1 : |-M.k * E * (z - M.r)| ≤ M.k * K * (1 + |M.r|) * u := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hk, abs_of_pos hE0]
    have : |z - M.r| ≤ (1 + |M.r|) * u := by
      calc |z - M.r| ≤ |z| + |M.r| := abs_sub _ _
        _ ≤ u + |M.r| * u := add_le_add hzu (le_mul_of_one_le_right hr0 hu1)
        _ = _ := by ring
    calc M.k * E * |z - M.r| ≤ M.k * K * ((1 + |M.r|) * u) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hEK hk.le) this (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hT2 : |M.k * E * M.ζ s * (c.m₁ s * b + c.m₂ s * z + c.m₄ s)| ≤ M.k * K ^ 3 * u := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hk, abs_of_pos hE0]
    calc M.k * E * |M.ζ s| * |c.m₁ s * b + c.m₂ s * z + c.m₄ s| ≤ M.k * K * K * (K * u) := by
          gcongr
      _ = _ := by ring
  have hT3 : |1 / 2 * M.σ ^ 2 * M.k ^ 2 * E ^ 2 * (p + piStar M c s 0 b)| ≤
      1 / 2 * M.σ ^ 2 * M.k ^ 2 * K ^ 2 * (A1 M K * u) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 * M.σ ^ 2 * M.k ^ 2 * E ^ 2)]
    have : E ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hE0.le hEK 2
    gcongr
  have hL : |LL M c z s p b| ≤ A2 M K * u := by
    unfold LL A2
    rw [← hE]
    calc |-M.k * E * (z - M.r) - M.k * E * M.ζ s * (c.m₁ s * b + c.m₂ s * z + c.m₄ s)
          + 1 / 2 * M.σ ^ 2 * M.k ^ 2 * E ^ 2 * (p + piStar M c s 0 b)|
        ≤ |-M.k * E * (z - M.r)| + |M.k * E * M.ζ s * (c.m₁ s * b + c.m₂ s * z + c.m₄ s)|
          + |1 / 2 * M.σ ^ 2 * M.k ^ 2 * E ^ 2 * (p + piStar M c s 0 b)| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ _ := by
          have := add_le_add (add_le_add hT1 hT2) hT3
          linarith
  -- `g^z`
  set f := fz c z s b with hf
  have hfb := hfz
  have hg2 : gz M c z s x b ^ 2 = (1 / M.k) ^ 2 * Real.exp (2 * (-M.k * E * x))
      * Real.exp (2 * f) := by
    unfold gz
    rw [← hE, ← hf]
    rw [mul_pow, neg_sq, ← Real.exp_nat_mul, mul_assoc ((1 / M.k) ^ 2), ← Real.exp_add]
    congr 2; push_cast; ring
  have hexpf : Real.exp (2 * f) ≤ Real.exp (2 * Fz) * Real.exp (2 * Bc * b ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  -- the action part
  have hdl : (p - piStar M c s 0 b) ^ 2 * LL M c z s p b ^ 2 ≤
      16 * (A1 M K * A2 M K) ^ 2 * (1 + z ^ 2) ^ 2 * (1 + b ^ 2 + p ^ 2) ^ 2 := by
    have e1 : (p - piStar M c s 0 b) ^ 2 ≤ (A1 M K * u) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    have e2 : LL M c z s p b ^ 2 ≤ (A2 M K * u) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hL 2
    have hu2 : u ^ 2 ≤ 4 * ((1 + z ^ 2) * (1 + b ^ 2 + p ^ 2)) := by
      have : u ^ 2 ≤ 4 * (1 + z ^ 2 + b ^ 2 + p ^ 2) := by
        rw [hu]
        linarith [sq_abs z, sq_abs b, sq_abs p, sq_nonneg (|z| - |b|), sq_nonneg (|z| - |p|),
          sq_nonneg (|b| - |p|), sq_nonneg (|z| - 1), sq_nonneg (|b| - 1), sq_nonneg (|p| - 1)]
      linarith [mul_nonneg (sq_nonneg z) (add_nonneg (sq_nonneg b) (sq_nonneg p))]
    have hu4 : u ^ 4 ≤ 16 * ((1 + z ^ 2) ^ 2 * (1 + b ^ 2 + p ^ 2) ^ 2) := by
      have := pow_le_pow_left₀ (sq_nonneg u) hu2 2
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ ≤ _ := this
        _ = _ := by ring
    calc (p - piStar M c s 0 b) ^ 2 * LL M c z s p b ^ 2
        ≤ (A1 M K * u) ^ 2 * (A2 M K * u) ^ 2 :=
          mul_le_mul e1 e2 (sq_nonneg _) (sq_nonneg _)
      _ = (A1 M K * A2 M K) ^ 2 * u ^ 4 := by ring
      _ ≤ (A1 M K * A2 M K) ^ 2 * (16 * ((1 + z ^ 2) ^ 2 * (1 + b ^ 2 + p ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left hu4 (sq_nonneg _)
      _ = _ := by ring
  -- Young
  set V := Real.exp (2 * Bc * b ^ 2) * (1 + b ^ 2 + p ^ 2) ^ 2 with hV
  have hV0 : 0 ≤ V := by positivity
  have hy := young_exp hm (2 * (-M.k * E * x)) hV0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ' : Real.exp ((1 + 1 / (m : ℝ)) * (2 * (-M.k * E * x))) ≤
      1 + Real.exp (-δ * M.k * E * x) := by
    have := exp_mono_le_one_add (y := -M.k * E * x) (by positivity) hδ
    calc Real.exp ((1 + 1 / (m : ℝ)) * (2 * (-M.k * E * x)))
        = Real.exp (2 * (1 + 1 / (m : ℝ)) * (-M.k * E * x)) := by ring_nf
      _ ≤ 1 + Real.exp (δ * (-M.k * E * x)) := this
      _ = _ := by ring_nf
  have hVp : V ^ (m + 1) ≤ 3 ^ (2 * (m + 1)) * (2 + ((2 * (m + 1)).factorial : ℝ)) *
      (Real.exp (c2g Bc m * b ^ 2) + p ^ (8 * (m + 1))) := by
    have e : V ^ (m + 1) = Real.exp ((2 * Bc * ((m : ℝ) + 1)) * b ^ 2) *
        (1 + b ^ 2 + p ^ 2) ^ (2 * (m + 1)) := by
      rw [hV, mul_pow, ← Real.exp_nat_mul, ← pow_mul]
      congr 2; push_cast; ring
    rw [e]
    have := V_pow_le (2 * (m + 1)) (2 * Bc * ((m : ℝ) + 1)) b p (mul_nonneg (mul_nonneg zero_le_two hBc) (by positivity))
    unfold c2g
    rw [show 4 * (2 * (m + 1)) = 8 * (m + 1) by ring] at this
    exact this
  -- assemble
  set Cst := 3 ^ (2 * (m + 1)) * (2 + ((2 * (m + 1)).factorial : ℝ)) with hCst
  have hC1 : 1 ≤ Cst := by
    have h1 : (1 : ℝ) ≤ 3 ^ (2 * (m + 1)) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 2 + ((2 * (m + 1)).factorial : ℝ) := by
      have : (0 : ℝ) ≤ ((2 * (m + 1)).factorial : ℝ) := by positivity
      linarith
    exact one_le_mul_of_one_le_of_one_le h1 h2
  set B0 := 16 * (A1 M K * A2 M K) ^ 2 * (1 / M.k) ^ 2 * (1 + z ^ 2) ^ 2 *
    Real.exp (2 * Fz) with hB0
  have hB00 : 0 ≤ B0 := by positivity
  have hKz : Kzg M K z Fz m = B0 * Cst := by rw [hB0, hCst]; rfl
  have hp8 : 0 ≤ p ^ (8 * (m + 1)) := by
    rw [show 8 * (m + 1) = 2 * (4 * (m + 1)) by ring, pow_mul]; positivity
  have hmain : (gz M c z s x b * (p - piStar M c s 0 b) * LL M c z s p b) ^ 2 ≤
      B0 * (Real.exp (2 * (-M.k * E * x)) * V) := by
    have e : (gz M c z s x b * (p - piStar M c s 0 b) * LL M c z s p b) ^ 2 =
        gz M c z s x b ^ 2 * ((p - piStar M c s 0 b) ^ 2 * LL M c z s p b ^ 2) := by ring
    rw [e, hg2]
    have hE2 := Real.exp_pos (2 * (-M.k * E * x))
    calc (1 / M.k) ^ 2 * Real.exp (2 * (-M.k * E * x)) * Real.exp (2 * f) *
          ((p - piStar M c s 0 b) ^ 2 * LL M c z s p b ^ 2)
        ≤ (1 / M.k) ^ 2 * Real.exp (2 * (-M.k * E * x)) *
          (Real.exp (2 * Fz) * Real.exp (2 * Bc * b ^ 2)) *
          (16 * (A1 M K * A2 M K) ^ 2 * (1 + z ^ 2) ^ 2 * (1 + b ^ 2 + p ^ 2) ^ 2) := by
          gcongr
      _ = B0 * (Real.exp (2 * (-M.k * E * x)) * V) := by rw [hB0, hV]; ring
  rw [hKz]
  calc (gz M c z s x b * (p - piStar M c s 0 b) * LL M c z s p b) ^ 2
      ≤ B0 * (Real.exp (2 * (-M.k * E * x)) * V) := hmain
    _ ≤ B0 * ((1 + Real.exp (-δ * M.k * E * x)) +
          Cst * (Real.exp (c2g Bc m * b ^ 2) + p ^ (8 * (m + 1)))) := by
        gcongr
        exact hy.trans (add_le_add hδ' hVp)
    _ ≤ B0 * Cst * (1 + Real.exp (-δ * M.k * E * x) + Real.exp (c2g Bc m * b ^ 2)
          + p ^ (8 * (m + 1))) := by
        have ea := Real.exp_pos (-δ * M.k * E * x)
        have eb := Real.exp_pos (c2g Bc m * b ^ 2)
        have key : (1 + Real.exp (-δ * M.k * E * x)) +
            Cst * (Real.exp (c2g Bc m * b ^ 2) + p ^ (8 * (m + 1))) ≤
            Cst * (1 + Real.exp (-δ * M.k * E * x) + Real.exp (c2g Bc m * b ^ 2)
              + p ^ (8 * (m + 1))) := by
          have : (1 + Real.exp (-δ * M.k * E * x)) ≤ Cst * (1 + Real.exp (-δ * M.k * E * x)) :=
            le_mul_of_one_le_left (by positivity) hC1
          linarith
        calc _ ≤ B0 * (Cst * (1 + Real.exp (-δ * M.k * E * x) + Real.exp (c2g Bc m * b ^ 2)
              + p ^ (8 * (m + 1)))) := mul_le_mul_of_nonneg_left key hB00
          _ = _ := by ring

end S3M



open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Interval

namespace S3M

open SmoothAmbEq.Gaussian PiI S3Meas S2B

variable {Ω : Type*} [MeasurableSpace Ω]

lemma G_le_Mj' {M : Model} {c : Coeffs} (hc : SolvesODE510 M c) (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) {K : ℝ} (hK : 1 ≤ K)
    (hKb : ∀ s ∈ Icc 0 M.T, |c.m₁ s| ≤ K ∧ |c.m₂ s| ≤ K ∧ |c.m₃ s| ≤ K ∧
      |c.m₄ s| ≤ K ∧ |c.m₅ s| ≤ K ∧ |c.m₆ s| ≤ K ∧ |AA M c s| ≤ K ∧ |M.ζ s| ≤ K ∧
      |Real.exp (M.r * (M.T - s))| ≤ K)
    {Fz Bc : ℝ} (hBc : 0 ≤ Bc) (z : ℝ)
    (hfz : ∀ s ∈ Icc 0 M.T, ∀ b, fz c z s b ≤ Fz + Bc * b ^ 2)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 2 * (1 + 1 / (m : ℝ)) ≤ δ) (π : Strategy)
    (t β : ℝ) (X : ℝ → Ω → ℝ) {s : ℝ} (hs : s ∈ Icc 0 M.T) (ω : Ω) :
    ENNReal.ofReal ((gen M z (π s (X s ω) (betaZ M W z t β s ω)) (gz M c z) s (X s ω)
      (betaZ M W z t β s ω)) ^ 2) ≤
        Mj M W π z t β (Kzg M K z Fz m) δ (c2g Bc m) (8 * (m + 1)) X s ω := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hKb s hs
  rw [gen_eq hc P W hW _ _ hs]
  unfold Mj
  apply ENNReal.ofReal_le_ofReal
  have := gen_pt_gen hK hBc h1 h2 h3 h4 h5 h6 h7 h8 h9 hm hδ z (π s (X s ω) (betaZ M W z t β s ω))
    (X s ω) (betaZ M W z t β s ω) (hfz s hs _)
  rwa [(show Even (8 * (m + 1)) from ⟨4 * (m + 1), by ring⟩).pow_abs]

/-- Kzg grows like `e^{2ε₀ z²}` when `Fz = ε₀/2 z² + A`. -/
lemma Kzg_le (M : Model) (K A : ℝ) (m : ℕ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (z : ℝ) :
    Kzg M K z (ε₀ / 2 * z ^ 2 + A) m ≤
      (16 * (A1 M K * A2 M K) ^ 2 * (1 / M.k) ^ 2 * (1 + 2 / ε₀) ^ 2 * Real.exp (2 * A) *
        (3 ^ (2 * (m + 1)) * (2 + ((2 * (m + 1)).factorial : ℝ)))) * Real.exp (2 * ε₀ * z ^ 2) := by
  unfold Kzg
  have h1 := one_add_sq_le hε₀ z
  have h2 : (1 + z ^ 2) ^ 2 ≤ ((1 + 2 / ε₀) * Real.exp (ε₀ / 2 * z ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have e : ((1 + 2 / ε₀) * Real.exp (ε₀ / 2 * z ^ 2)) ^ 2 * Real.exp (2 * (ε₀ / 2 * z ^ 2 + A)) =
      (1 + 2 / ε₀) ^ 2 * Real.exp (2 * A) * Real.exp (2 * ε₀ * z ^ 2) := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc ((1 + 2 / ε₀) ^ 2), ← Real.exp_add,
      mul_assoc ((1 + 2 / ε₀) ^ 2), ← Real.exp_add]
    congr 2; push_cast; ring
  have hc0 : 0 ≤ 16 * (A1 M K * A2 M K) ^ 2 * (1 / M.k) ^ 2 := by positivity
  have hd0 : 0 ≤ (3 ^ (2 * (m + 1)) * (2 + ((2 * (m + 1)).factorial : ℝ))) := by positivity
  calc 16 * (A1 M K * A2 M K) ^ 2 * (1 / M.k) ^ 2 * (1 + z ^ 2) ^ 2 *
        Real.exp (2 * (ε₀ / 2 * z ^ 2 + A)) * (3 ^ (2 * (m + 1)) * (2 + ((2 * (m + 1)).factorial : ℝ)))
      ≤ 16 * (A1 M K * A2 M K) ^ 2 * (1 / M.k) ^ 2 * ((1 + 2 / ε₀) * Real.exp (ε₀ / 2 * z ^ 2)) ^ 2 *
        Real.exp (2 * (ε₀ / 2 * z ^ 2 + A)) * (3 ^ (2 * (m + 1)) * (2 + ((2 * (m + 1)).factorial : ℝ))) := by
        gcongr
    _ = _ := by
        rw [mul_assoc (16 * (A1 M K * A2 M K) ^ 2 * (1 / M.k) ^ 2), e]; ring

lemma fin_arith {Kc D C1 C2 R ε ε₀ z : ℝ} (hε₀ : ε₀ = ε / 4) (hε : 0 < ε) (hD0 : 0 ≤ D)
    (hC1 : 0 ≤ C1) (hR : 0 ≤ R) (hC2 : 0 ≤ C2) (hK' : Kc ≤ D * Real.exp (2 * ε₀ * z ^ 2)) :
    Kc * (1 + C1 * Real.exp (ε₀ * z ^ 2) + R * Real.exp (ε₀ * z ^ 2) + C2 * Real.exp (ε₀ * z ^ 2))
      ≤ (D + 1) * (1 + C1 + R + C2) * Real.exp (ε * z ^ 2) := by
  set E1 := Real.exp (ε₀ * z ^ 2) with hE1
  have he1 : 1 ≤ E1 := Real.one_le_exp (by rw [hε₀]; positivity)
  have hsum : 1 + C1 * E1 + R * E1 + C2 * E1 ≤ (1 + C1 + R + C2) * E1 := by
    rw [show (1 + C1 + R + C2) * E1 = E1 + C1 * E1 + R * E1 + C2 * E1 by ring]; linarith
  have hexp : Real.exp (2 * ε₀ * z ^ 2) * E1 ≤ Real.exp (ε * z ^ 2) := by
    rw [hE1, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have : 0 ≤ ε * z ^ 2 := by positivity
    rw [hε₀]; linarith
  have hS0 : 0 ≤ 1 + C1 + R + C2 := by positivity
  have hKc0 : 0 ≤ 1 + C1 * E1 + R * E1 + C2 * E1 := by positivity
  calc Kc * (1 + C1 * E1 + R * E1 + C2 * E1)
      ≤ (D * Real.exp (2 * ε₀ * z ^ 2)) * ((1 + C1 + R + C2) * E1) := by
        rcases le_total 0 Kc with h | h
        · exact mul_le_mul hK' hsum hKc0 (by positivity)
        · calc Kc * (1 + C1 * E1 + R * E1 + C2 * E1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hKc0
            _ ≤ _ := by positivity
    _ = D * (1 + C1 + R + C2) * (Real.exp (2 * ε₀ * z ^ 2) * E1) := by ring
    _ ≤ D * (1 + C1 + R + C2) * Real.exp (ε * z ^ 2) := by gcongr
    _ ≤ _ := by gcongr; linarith

/-- **End of Appendix G, Step 3**: `E[f_h²] ≤ C e^{εz²}` uniformly in `h` (measurable `π`). -/
theorem step3_moment {M : Model} {a : ℝ} (ha : IsAlphaStar M a) (hα : a < M.α) {c : Coeffs}
    (hc : SolvesODE510 M c) (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ)
    (hW : IsBrownianReal W P) (π : Strategy)
    (hπm : Measurable (fun q : ℝ × ℝ × ℝ => π q.1 q.2.1 q.2.2)) (hπ : AdmissibleII M P W π)
    (t : ℝ) (ht : t ∈ Ico 0 M.T) (x β : ℝ) :
    ∀ ε > (0 : ℝ), ∃ tt ∈ Ioo t M.T, ∃ C > (0 : ℝ), ∀ z : ℝ, ∀ X : ℝ → Ω → ℝ,
      IsInsideWealth M P W π z t x β X → ∀ h : ℝ, 0 < h → h < tt - t →
      ∫⁻ ω, ENNReal.ofReal (((1 / h) *
          ∫ s in t..t + h, gen M z (π s (X s ω) (betaZ M W z t β s ω)) (gz M c z) s (X s ω)
            (betaZ M W z t β s ω)) ^ 2) ∂P ≤ ENNReal.ofReal (C * Real.exp (ε * z ^ 2)) := by
  intro ε hε
  set ε₀ := ε / 4 with hε₀def
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨K, hK1, hKb⟩ := coef_bound hc
  have hK0 : 0 ≤ K := by linarith
  have hm3 := m3_nonpos ha hα hc
  set A := 2 * K + K ^ 2 / ε₀ with hA
  set B := 3 / 2 * K + K ^ 2 / ε₀ with hB
  have hB0 : 0 ≤ B := by positivity
  have hfz : ∀ z, ∀ s ∈ Icc 0 M.T, ∀ b, fz c z s b ≤ (ε₀ / 2 * z ^ 2 + A) + B * b ^ 2 := by
    intro z s hs b
    obtain ⟨h1, h2, -, h4, h5, h6, -⟩ := hKb s hs
    have := fz_eps hK0 hε₀ h1 h2 h4 h5 h6 (hm3 s hs) z b
    rw [← hB, ← hA] at this
    linarith
  obtain ⟨δ, hδ2, tt1, htt1, C1, hC1, h54⟩ := hπ t ht x β ε₀ hε₀ 3 (by norm_num)
  obtain ⟨m, hm1, hmδ⟩ := choose_m hδ2
  obtain ⟨δ', -, tt2, htt2, C2, hC2, h55⟩ :=
    hπ t ht x β ε₀ hε₀ ((8 * (m + 1) : ℕ) : ℝ)
      (by push_cast; linarith [(by exact_mod_cast hm1 : (1 : ℝ) ≤ m)])
  have hc2 : 0 < c2g B m := by unfold c2g; positivity
  obtain ⟨h₁, hh₁, hC1'⟩ := lemma_C_1 M (c2g B m) hc2 ε₀ hε₀
  set tt := min (min tt1 tt2) (t + h₁ / 2) with htt
  have htt_gt : t < tt := lt_min (lt_min htt1.1 htt2.1) (by linarith)
  have htt_lt : tt < M.T := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt htt1.2)
  set Q := 3 * c2g B m * M.σ₀ ^ 4 * (M.ζ M.T ^ 2)⁻¹ * β ^ 2 with hQ
  set D := 16 * (A1 M K * A2 M K) ^ 2 * (1 / M.k) ^ 2 * (1 + 2 / ε₀) ^ 2 * Real.exp (2 * A) *
    (3 ^ (2 * (m + 1)) * (2 + ((2 * (m + 1)).factorial : ℝ))) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨tt, ⟨htt_gt, htt_lt⟩, (D + 1) * (1 + C1 + Real.sqrt 2 * Real.exp Q + C2),
    by positivity, ?_⟩
  intro z X hX h hh0 hh1
  set N := 8 * (m + 1) with hN
  set Fz := ε₀ / 2 * z ^ 2 + A with hFz
  set Kc := Kzg M K z Fz m with hKc
  have hKc0 : 0 ≤ Kc := Kzg_nonneg M z Fz m
  set a1 := C1 * Real.exp (ε₀ * z ^ 2) with ha1
  set a2 := Real.sqrt 2 * Real.exp (ε₀ * z ^ 2 + Q) with ha2
  set a3 := C2 * Real.exp (ε₀ * z ^ 2) with ha3
  have ha10 : 0 ≤ a1 := by positivity
  have ha20 : 0 ≤ a2 := by positivity
  have ha30 : 0 ≤ a3 := by positivity
  have hX1 := hX.1
  have hXa : ∀ s ∈ Icc t M.T, AEMeasurable (X s) P :=
    fun s hs => aem_slice P W hW t _ (hX1 s hs)
  -- the final constant
  have hfin : Kc * (1 + a1 + a2 + a3) ≤ (D + 1) * (1 + C1 + Real.sqrt 2 * Real.exp Q + C2) *
      Real.exp (ε * z ^ 2) := by
    have e2 : a2 = Real.sqrt 2 * Real.exp Q * Real.exp (ε₀ * z ^ 2) := by
      rw [ha2, Real.exp_add]; ring
    rw [e2, ha1, ha3]
    exact fin_arith hε₀def hε hD0 hC1.le (by positivity) hC2.le (Kzg_le M K A m hε₀ z)
  -- the per-time bound
  have hpt : ∀ s ∈ Ico t tt, ∫⁻ ω, Mj M W π z t β Kc δ (c2g B m) N X s ω ∂P ≤
      ENNReal.ofReal (Kc * (1 + a1 + a2 + a3)) := by
    intro s hs
    have hs1 : s ∈ Icc t tt1 := ⟨hs.1, (hs.2.le.trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
    have hs2 : s ∈ Icc t tt2 := ⟨hs.1, (hs.2.le.trans ((min_le_left _ _).trans (min_le_right _ _)))⟩
    have hsT : s ∈ Icc t M.T := ⟨hs.1, (hs.2.trans htt_lt).le⟩
    have hs3 : s ∈ Ico t (min (t + h₁) M.T) := by
      refine ⟨hs.1, lt_min ?_ (hs.2.trans htt_lt)⟩
      have : tt ≤ t + h₁ / 2 := min_le_right _ _
      linarith [hs.2]
    have e1 := (h54 z X hX s hs1).1
    have e3 := (h55 z X hX s hs2).2
    have e2 := (hC1' P W hW t ht β z).2 s hs3
    refine per_time P W hW π hπm (hXa s hsT) N hKc0 ha10 ha20 ha30 e1 e2 ?_
    have : ∀ ω, ENNReal.ofReal (|π s (X s ω) (betaZ M W z t β s ω)| ^ N) =
        ENNReal.ofReal (|π s (X s ω) (betaZ M W z t β s ω)| ^ ((N : ℕ) : ℝ)) := by
      intro ω; rw [Real.rpow_natCast]
    rw [lintegral_congr this]; exact e3
  have hXc := hX.2.1
  have hβc : ∀ᵐ ω ∂P, ContinuousOn (fun s => betaZ M W z t β s ω) (Icc t M.T) := by
    filter_upwards [hW.cont] with ω hω
    exact (betaZ_cont (M := M) W z t β ω hω).mono (Icc_subset_Icc_left ht.1)
  have hβa : ∀ s ∈ Icc t M.T, AEMeasurable (fun ω => betaZ M W z t β s ω) P :=
    fun s _ => betaZ_aem' hW z t β s
  have hΨ : Measurable (fun q : ℝ × ℝ × ℝ => ENNReal.ofReal (Kc * (1 +
      Real.exp (-δ * M.k * Real.exp (M.r * (M.T - q.1)) * q.2.1) + Real.exp (c2g B m * q.2.2 ^ 2)
      + |π q.1 q.2.1 q.2.2| ^ N))) := by fun_prop
  have hS : Ioc t (t + h) ⊆ Icc t M.T := fun s hs => ⟨hs.1.le, by linarith [hs.2]⟩
  have hS' : ∀ s ∈ Ioc t (t + h), s ∈ Icc 0 M.T := fun s hs => ⟨ht.1.trans hs.1.le, (hS hs).2⟩
  have hXj := joint_aem P X ht.2.le hXa hXc measurableSet_Ioc hS volume
  have hβj := joint_aem P (fun s ω => betaZ M W z t β s ω) ht.2.le hβa hβc
    measurableSet_Ioc hS volume
  have htrip : AEMeasurable (fun q : Ω × ℝ => (q.2, X q.2 q.1, betaZ M W z t β q.2 q.1))
      (P.prod (volume.restrict (Ioc t (t + h)))) :=
    measurable_snd.aemeasurable.prodMk (hXj.prodMk hβj)
  have hMj : AEMeasurable (fun q : Ω × ℝ => Mj M W π z t β Kc δ (c2g B m) N X q.2 q.1)
      (P.prod (volume.restrict (Ioc t (t + h)))) := by
    have := hΨ.comp_aemeasurable htrip
    unfold Mj; exact this
  refine (L2_bound P (fun ω s => gen M z (π s (X s ω) (betaZ M W z t β s ω)) (gz M c z) s
      (X s ω) (betaZ M W z t β s ω)) (fun s ω => Mj M W π z t β Kc δ (c2g B m) N X s ω) hh0
      hMj ?_ ?_).trans (ENNReal.ofReal_le_ofReal hfin)
  · intro ω s hs
    exact G_le_Mj' hc P W hW hK1 hKb hB0 z (hfz z) hm1 hmδ π t β X (hS' s hs) ω
  · intro s hs
    exact hpt s ⟨hs.1.le, by linarith [hs.2]⟩

end S3M



open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Interval

namespace S4B

open SmoothAmbEq.Gaussian PiI S3M S2B

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Jensen: `(E f)² ≤ E f²`, valid for every function. -/
lemma sq_integral_le (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) :
    ENNReal.ofReal ((∫ ω, f ω ∂P) ^ 2) ≤ ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P := by
  by_cases hi : Integrable f P
  swap
  · rw [integral_undef hi]; simp
  by_cases hfin : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P = ∞
  · rw [hfin]; exact le_top
  have hi2 : Integrable (fun ω => f ω ^ 2) P := by
    refine ⟨hi.aestronglyMeasurable.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    have : (fun ω => ‖f ω ^ 2‖ₑ) = fun ω => ENNReal.ofReal (f ω ^ 2) := by
      funext ω; rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    rw [this]; exact lt_top_iff_ne_top.mpr hfin
  rw [← ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun ω => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  set A := ∫ ω, f ω ∂P with hA
  have hpos : 0 ≤ ∫ ω, (f ω - A) ^ 2 ∂P := integral_nonneg (fun ω => sq_nonneg _)
  have hexp : ∫ ω, (f ω - A) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) - A ^ 2 := by
    have e : (fun ω => (f ω - A) ^ 2) = fun ω => (f ω ^ 2 - 2 * A * f ω) + A ^ 2 := by
      funext ω; ring
    have hs1 : Integrable (fun ω => f ω ^ 2 - 2 * A * f ω) P := hi2.sub (hi.const_mul _)
    have hs2 : Integrable (fun ω => 2 * A * f ω) P := hi.const_mul _
    rw [e, integral_add hs1 (integrable_const _), integral_sub hi2 hs2, integral_const_mul,
      integral_const, probReal_univ, one_smul, ← hA]
    ring
  linarith

/-- `0 ≤ φ'(g) ≤ Y^{α-1}` when `0 < -g ≤ Y` and `α ≥ 1`. -/
lemma phi'_le {M : Model} (hα1 : 1 ≤ M.α) {g Y : ℝ} (hg : 0 < -g) (hY : -g ≤ Y) :
    0 ≤ M.φ' g ∧ M.φ' g ≤ Y ^ (M.α - 1) := by
  unfold Model.φ'
  exact ⟨Real.rpow_nonneg hg.le _, Real.rpow_le_rpow hg.le hY (by linarith)⟩

/-- **Appendix G, Step 4** (quantitative part), `α ≥ 1`, measurable `π`. -/
theorem step4_bound {M : Model} {a : ℝ} (ha : IsAlphaStar M a) (hα : a < M.α) (hα1 : 1 ≤ M.α)
    {c : Coeffs} (hc : SolvesODE510 M c) (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (π : Strategy)
    (hπm : Measurable (fun q : ℝ × ℝ × ℝ => π q.1 q.2.1 q.2.2)) (hπ : Admissible M P W π)
    (t : ℝ) (ht : t ∈ Ico 0 M.T) (x β : ℝ) :
    ∃ tt ∈ Ioo t M.T, ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < tt - t →
      ∫⁻ z, ENNReal.ofReal ((M.φ' (gz M c z t x β) *
          ∫ ω, (1 / h) * (∫ s in t..t + h,
            gen M z (π s (insideWealth M P W π z t x β s ω) (betaZ M W z t β s ω)) (gz M c z) s
              (insideWealth M P W π z t x β s ω) (betaZ M W z t β s ω)) ∂P) ^ 2)
        ∂(posterior M t β) ≤ ENNReal.ofReal C := by
  have hζ : 0 < M.ζ t := zeta_pos M ht.1
  set ε := 1 / (4 * (2 * M.α - 1) * M.ζ t) with hεdef
  have hα2 : 0 < 2 * M.α - 1 := by linarith
  have hε : 0 < ε := by positivity
  obtain ⟨C₁, hC₁, C₂, hC₂, hg⟩ := step2_bounds ha hα hc ε hε
  obtain ⟨tt, htt, C₃, hC₃, hmom⟩ := step3_moment ha hα hc P W hW π hπm hπ.2 t ht x β ε hε
  set Y0 := C₁ * Real.exp (-M.k * Real.exp (M.r * (M.T - t)) * x + C₂ * β ^ 2) with hY0
  have hY00 : 0 < Y0 := by positivity
  set K0 := (Y0 ^ (M.α - 1)) ^ 2 * C₃ with hK0
  set a' := (2 * M.α - 1) * ε with ha'
  have hav : 2 * a' * ((M.ζ t).toNNReal : ℝ) < 1 := by
    rw [Real.coe_toNNReal _ hζ.le, ha', hεdef]
    field_simp
    nlinarith
  have hC2 := ((lemma_C_2 β a' 0 (M.ζ t).toNNReal).1 hav).1
  set G := 1 / Real.sqrt (1 - 2 * a' * ((M.ζ t).toNNReal : ℝ)) *
    Real.exp ((2 * a' * β ^ 2 + 2 * β * 0 + 0 ^ 2 * ((M.ζ t).toNNReal : ℝ)) /
      (2 * (1 - 2 * a' * ((M.ζ t).toNNReal : ℝ)))) with hG
  refine ⟨tt, htt, K0 * G, fun h hh0 hh1 => ?_⟩
  have hpt : ∀ z, ENNReal.ofReal ((M.φ' (gz M c z t x β) *
          ∫ ω, (1 / h) * (∫ s in t..t + h,
            gen M z (π s (insideWealth M P W π z t x β s ω) (betaZ M W z t β s ω)) (gz M c z) s
              (insideWealth M P W π z t x β s ω) (betaZ M W z t β s ω)) ∂P) ^ 2) ≤
        ENNReal.ofReal K0 * ENNReal.ofReal (Real.exp (a' * z ^ 2 + 0 * z)) := by
    intro z
    set X := insideWealth M P W π z t x β with hX
    have hXw : IsInsideWealth M P W π z t x β X :=
      Classical.epsilon_spec ((hπ.1 z t ⟨ht.1, ht.2.le⟩ x β).1)
    set F := ∫ ω, (1 / h) * (∫ s in t..t + h, gen M z (π s (X s ω) (betaZ M W z t β s ω))
      (gz M c z) s (X s ω) (betaZ M W z t β s ω)) ∂P with hF
    have hF2 : F ^ 2 ≤ C₃ * Real.exp (ε * z ^ 2) := by
      have h1 := (sq_integral_le P _).trans (hmom z X hXw h hh0 hh1)
      rwa [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    -- the bound on `φ'`
    have hgt := (hg z t ⟨ht.1, ht.2.le⟩ x β).1
    have hgneg : 0 < -gz M c z t x β := by
      unfold gz; have := Real.exp_pos (-M.k * Real.exp (M.r * (M.T - t)) * x + fz c z t β)
      have hk := M.hk
      have : 0 < 1 / M.k := by positivity
      nlinarith
    have hgY : -gz M c z t x β ≤ Y0 * Real.exp (ε * z ^ 2) := by
      have e : C₁ * Real.exp (-M.k * Real.exp (M.r * (M.T - t)) * x + C₂ * β ^ 2 + ε * z ^ 2) =
          Y0 * Real.exp (ε * z ^ 2) := by rw [hY0, Real.exp_add]; ring
      rw [← e]; exact (neg_le_abs _).trans hgt
    obtain ⟨hφ0, hφ⟩ := phi'_le hα1 hgneg hgY
    have hYr : (Y0 * Real.exp (ε * z ^ 2)) ^ (M.α - 1) =
        Y0 ^ (M.α - 1) * Real.exp ((M.α - 1) * (ε * z ^ 2)) := by
      rw [Real.mul_rpow hY00.le (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
    rw [hYr] at hφ
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hφ2 : M.φ' (gz M c z t x β) ^ 2 ≤ (Y0 ^ (M.α - 1)) ^ 2 *
        Real.exp (2 * ((M.α - 1) * (ε * z ^ 2))) := by
      calc M.φ' (gz M c z t x β) ^ 2 ≤ (Y0 ^ (M.α - 1) * Real.exp ((M.α - 1) * (ε * z ^ 2))) ^ 2 :=
            pow_le_pow_left₀ hφ0 hφ 2
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    calc (M.φ' (gz M c z t x β) * F) ^ 2 = M.φ' (gz M c z t x β) ^ 2 * F ^ 2 := by ring
      _ ≤ ((Y0 ^ (M.α - 1)) ^ 2 * Real.exp (2 * ((M.α - 1) * (ε * z ^ 2)))) *
          (C₃ * Real.exp (ε * z ^ 2)) := mul_le_mul hφ2 hF2 (sq_nonneg _) (by positivity)
      _ = K0 * Real.exp (a' * z ^ 2 + 0 * z) := by
          rw [hK0, ha', mul_mul_mul_comm, ← Real.exp_add]; congr 2 <;> ring
  calc _ ≤ ∫⁻ z, ENNReal.ofReal K0 * ENNReal.ofReal (Real.exp (a' * z ^ 2 + 0 * z))
        ∂(posterior M t β) := lintegral_mono hpt
    _ = ENNReal.ofReal K0 * ENNReal.ofReal G := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        unfold SmoothAmbEq.Gaussian.posterior
        rw [hC2]
    _ = ENNReal.ofReal (K0 * G) := (ENNReal.ofReal_mul (by positivity)).symm

end S4B




open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (a : ℝ) (ha : IsAlphaStar M a)
    (hα : max a (1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T))) < M.α) (hα1 : 1 ≤ M.α) (c : Coeffs)
    (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P)
    (π : Strategy) (hπm : Measurable (fun q : ℝ × ℝ × ℝ => π q.1 q.2.1 q.2.2))
    (hπ : Admissible M P W π) (t : ℝ) (ht : t ∈ Ico 0 M.T) (x β : ℝ) :
    ∃ tt ∈ Ioo t M.T, ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < tt - t →
      ∫⁻ z, ENNReal.ofReal ((M.φ' (gz M c z t x β) *
          ∫ ω, (1 / h) * (∫ s in t..t + h,
            gen M z (π s (insideWealth M P W π z t x β s ω) (betaZ M W z t β s ω)) (gz M c z) s
              (insideWealth M P W π z t x β s ω) (betaZ M W z t β s ω)) ∂P) ^ 2)
        ∂(posterior M t β) ≤ ENNReal.ofReal C :=
  S4B.step4_bound ha ((le_max_left _ _).trans_lt hα) hα1 hc P W hW π hπm hπ t ht x β

