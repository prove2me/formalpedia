-- Prove2me | solution 1 for EthierKurtz.SMI.mds_maximal_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:47:28.275906+00:00
-- url     : https://prove2.me/submissions/818b1396-9de8-4a3c-8f56-705a53aa4a55

import Mathlib

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI.MdsMaximalTailAux

set_option linter.unusedSectionVars false

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

lemma integral_mul_eq_zero {m : MeasurableSpace Ω} (hm : m ≤ m0) {X d : Ω → ℝ}
    (hX : StronglyMeasurable[m] X) (hX2 : MemLp X 2 P) (hd2 : MemLp d 2 P)
    (hd : P[d | m] =ᵐ[P] 0) : ∫ ω, X ω * d ω ∂P = 0 := by
  have hint : Integrable (X * d) P := hX2.integrable_mul hd2
  have h1 := condExp_mul_of_stronglyMeasurable_left hX hint (hd2.integrable one_le_two)
  calc ∫ ω, X ω * d ω ∂P = ∫ ω, (P[X * d | m]) ω ∂P := by rw [integral_condExp hm]; rfl
    _ = ∫ ω, (X * P[d|m]) ω ∂P := integral_congr_ae h1
    _ = 0 := by
        rw [integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
        · simp
        filter_upwards [hd] with ω hω; simp [hω]

lemma integral_sq_sub_condExp_le {m : MeasurableSpace Ω} (hm : m ≤ m0) {T : Ω → ℝ}
    (hT : MemLp T 2 P) : ∫ ω, (T ω - (P[T|m]) ω) ^ 2 ∂P ≤ ∫ ω, (T ω) ^ 2 ∂P := by
  set Y := P[T|m]
  have hY : MemLp Y 2 P := MemLp.condExp one_le_two hT
  have hYm : StronglyMeasurable[m] Y := stronglyMeasurable_condExp
  have hTY : MemLp (fun ω => T ω - Y ω) 2 P := hT.sub hY
  have hc : P[fun ω => T ω - Y ω | m] =ᵐ[P] 0 := by
    have h1 := condExp_sub (hT.integrable one_le_two) (hY.integrable one_le_two) m
    have h2 : P[Y|m] = Y := condExp_of_stronglyMeasurable hm hYm (hY.integrable one_le_two)
    filter_upwards [h1] with ω hω
    simp only [Pi.sub_apply] at hω
    change (P[T - Y|m]) ω = 0
    rw [hω, h2]; simp [Y]
  have h0 := integral_mul_eq_zero hm hYm hY hTY hc
  have i1 : Integrable (fun ω => (T ω - Y ω) ^ 2) P := hTY.integrable_sq
  have i2 : Integrable (fun ω => (Y ω) ^ 2) P := hY.integrable_sq
  have i3 : Integrable (fun ω => Y ω * (T ω - Y ω)) P := hY.integrable_mul hTY
  have : ∫ ω, (T ω) ^ 2 ∂P = ∫ ω, (T ω - Y ω) ^ 2 ∂P + 2 * ∫ ω, Y ω * (T ω - Y ω) ∂P
      + ∫ ω, (Y ω) ^ 2 ∂P := by
    rw [← integral_const_mul]
    have e : (fun ω => (T ω) ^ 2) = fun ω => ((T ω - Y ω) ^ 2 + 2 * (Y ω * (T ω - Y ω))) + (Y ω) ^ 2 := by
      ext ω; ring
    have i4 : Integrable (fun ω => (T ω - Y ω) ^ 2 + 2 * (Y ω * (T ω - Y ω))) P :=
      i1.add (i3.const_mul 2)
    rw [e, integral_add i4 i2, integral_add i1 (i3.const_mul 2)]
  rw [this, h0]
  have : 0 ≤ ∫ ω, (Y ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  linarith


/-- partial sums -/
def psum (d : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ := fun ω => ∑ k ∈ range (n + 1), d k ω

lemma psum_succ (d : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : psum d (n+1) ω = psum d n ω + d (n+1) ω := by
  simp [psum, sum_range_succ _ (n+1)]

structure IsMDS (ℱ : Filtration ℕ m0) (P : Measure Ω) (d : ℕ → Ω → ℝ) : Prop where
  meas : ∀ k, StronglyMeasurable[ℱ k] (d k)
  memLp : ∀ k, MemLp (d k) 2 P
  cond : ∀ k, P[d (k+1) | ℱ k] =ᵐ[P] 0

variable {ℱ : Filtration ℕ m0} {d : ℕ → Ω → ℝ}

lemma IsMDS.psum_meas (h : IsMDS ℱ P d) (n : ℕ) : StronglyMeasurable[ℱ n] (psum d n) := by
  unfold psum
  refine Finset.stronglyMeasurable_fun_sum _ (fun k hk => ?_)
  exact (h.meas k).mono (ℱ.mono (Nat.lt_succ_iff.mp (mem_range.mp hk)))

lemma IsMDS.psum_memLp (h : IsMDS ℱ P d) (n : ℕ) : MemLp (psum d n) 2 P := by
  unfold psum
  exact memLp_finsetSum _ (fun k _ => h.memLp k)

lemma IsMDS.integral_psum_sq (h : IsMDS ℱ P d) (n : ℕ) :
    ∫ ω, (psum d n ω)^2 ∂P = ∑ k ∈ range (n+1), ∫ ω, (d k ω)^2 ∂P := by
  induction n with
  | zero => simp [psum]
  | succ n ih =>
    have h0 := integral_mul_eq_zero (ℱ.le n) (h.psum_meas n) (h.psum_memLp n) (h.memLp (n+1))
      (h.cond n)
    have i1 := (h.psum_memLp n).integrable_sq
    have i2 := (h.memLp (n+1)).integrable_sq
    have i3 : Integrable (fun ω => psum d n ω * d (n+1) ω) P :=
      (h.psum_memLp n).integrable_mul (h.memLp (n+1))
    have e : (fun ω => (psum d (n+1) ω)^2)
        = fun ω => ((psum d n ω)^2 + 2 * (psum d n ω * d (n+1) ω)) + (d (n+1) ω)^2 := by
      ext ω; rw [psum_succ]; ring
    have i4 : Integrable (fun ω => (psum d n ω)^2 + 2 * (psum d n ω * d (n+1) ω)) P :=
      i1.add (i3.const_mul 2)
    rw [e, integral_add i4 i2, integral_add i1 (i3.const_mul 2), integral_const_mul, h0, ih,
      sum_range_succ _ (n+1)]
    ring

lemma IsMDS.submartingale_sq (h : IsMDS ℱ P d) :
    Submartingale (fun n ω => (psum d n ω)^2) ℱ P := by
  refine submartingale_nat (fun n => ?_) (fun n => (h.psum_memLp n).integrable_sq) (fun n => ?_)
  · exact (h.psum_meas n).pow 2
  · show (fun ω => (psum d n ω)^2) ≤ᵐ[P] P[(fun ω => (psum d (n+1) ω)^2) | ℱ n]
    have i1 := (h.psum_memLp n).integrable_sq
    have i2 := (h.memLp (n+1)).integrable_sq
    have i3 : Integrable ((fun ω => 2 * psum d n ω) * d (n+1)) P :=
      ((h.psum_memLp n).const_mul 2).integrable_mul (h.memLp (n+1))
    have e : (fun ω => (psum d (n+1) ω)^2) = (fun ω => (psum d n ω)^2)
        + ((fun ω => 2 * psum d n ω) * d (n+1)) + (fun ω => (d (n+1) ω)^2) := by
      ext ω; simp only [psum_succ, Pi.add_apply, Pi.mul_apply]; ring
    have hS2 : StronglyMeasurable[ℱ n] (fun ω => (psum d n ω)^2) := (h.psum_meas n).pow 2
    have hS2' : StronglyMeasurable[ℱ n] (fun ω => 2 * psum d n ω) := (h.psum_meas n).const_mul 2
    have c1 := condExp_add (i1.add i3) i2 (ℱ n)
    have c2 := condExp_add i1 i3 (ℱ n)
    have c3 := condExp_mul_of_stronglyMeasurable_left hS2' i3
      ((h.memLp (n+1)).integrable one_le_two)
    have c4 : P[fun ω => (psum d n ω)^2 | ℱ n] = fun ω => (psum d n ω)^2 :=
      condExp_of_stronglyMeasurable (ℱ.le n) hS2 i1
    have c5 : 0 ≤ᵐ[P] P[fun ω => (d (n+1) ω)^2 | ℱ n] :=
      condExp_nonneg (ae_of_all _ fun ω => sq_nonneg _)
    rw [e]
    filter_upwards [c1, c2, c3, c5, h.cond n] with ω h1 h2 h3 h5 h6
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, c4, Pi.mul_apply, h6]
    simp only [Pi.zero_apply, mul_zero, add_zero]
    have := h5; simp only [Pi.zero_apply] at this
    linarith

lemma IsMDS.maximal (h : IsMDS ℱ P d) (x : ℝ) (N : ℕ) :
    x^2 * (P {ω | x^2 ≤ (range (N+1)).sup' nonempty_range_add_one
        (fun k => (psum d k ω)^2)}).toReal
      ≤ ∫ ω in {ω | x^2 ≤ (range (N+1)).sup' nonempty_range_add_one
        (fun k => (psum d k ω)^2)}, (psum d N ω)^2 ∂P := by
  have h1 := maximal_ineq h.submartingale_sq (fun n ω => sq_nonneg _) (ε := (x^2).toNNReal) N
  have hε : ((x^2).toNNReal : ℝ) = x^2 := Real.coe_toNNReal _ (sq_nonneg x)
  rw [hε] at h1
  have hI : 0 ≤ ∫ ω in {ω | x^2 ≤ (range (N+1)).sup' nonempty_range_add_one
        (fun k => (psum d k ω)^2)}, (psum d N ω)^2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have h2 := ENNReal.toReal_le_of_le_ofReal hI h1
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hε] at h2
  exact h2

lemma IsMDS.maximal_L2 (h : IsMDS ℱ P d) {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (P {ω | x^2 ≤ (range (N+1)).sup' nonempty_range_add_one
        (fun k => (psum d k ω)^2)}).toReal ≤ (∫ ω, (psum d N ω)^2 ∂P) / x^2 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (h.maximal x N).trans ?_
  exact setIntegral_le_integral (h.psum_memLp N).integrable_sq
    (ae_of_all _ fun ω => sq_nonneg _)

lemma IsMDS.maximal_L4 (h : IsMDS ℱ P d) {x : ℝ} (hx : 0 < x) (N : ℕ)
    (h4 : Integrable (fun ω => (psum d N ω)^4) P) :
    (P {ω | x^2 ≤ (range (N+1)).sup' nonempty_range_add_one
        (fun k => (psum d k ω)^2)}).toReal ≤ (∫ ω, (psum d N ω)^4 ∂P) / x^4 := by
  set A := {ω | x^2 ≤ (range (N+1)).sup' nonempty_range_add_one (fun k => (psum d k ω)^2)}
  have h1 := h.maximal x N
  have hx2 : 0 < x^2 := by positivity
  have h2 : ∫ ω in A, (psum d N ω)^2 ∂P ≤ ∫ ω in A, ((psum d N ω)^4 / (2 * x^2) + x^2/2) ∂P := by
    refine setIntegral_mono (h.psum_memLp N).integrable_sq.integrableOn
      ((h4.div_const _).add (integrable_const _)).integrableOn (fun ω => ?_)
    have : (psum d N ω)^2 * (2 * x^2) ≤ (psum d N ω)^4 + x^2/2 * (2 * x^2) := by
      nlinarith [sq_nonneg ((psum d N ω)^2 - x^2)]
    have := (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2 * x^2)).2 this
    rw [mul_div_assoc, div_self (by positivity), mul_one, add_div, mul_div_assoc, div_self (by positivity), mul_one] at this
    exact this
  rw [integral_add (h4.div_const _).integrableOn (integrable_const _), setIntegral_const,
    integral_div] at h2
  have h3 : ∫ ω in A, (psum d N ω)^4 ∂P ≤ ∫ ω, (psum d N ω)^4 ∂P :=
    setIntegral_le_integral h4 (ae_of_all _ fun ω => by positivity)
  have hA : (P A).toReal = P.real A := rfl
  rw [le_div_iff₀ (by positivity)]
  simp only [smul_eq_mul] at h2
  rw [← hA] at h2
  have h5 : (∫ ω in A, (psum d N ω)^4 ∂P) / (2 * x^2) ≤ (∫ ω, (psum d N ω)^4 ∂P) / (2 * x^2) :=
    div_le_div_of_nonneg_right h3 (by positivity)
  have h6 : x^2 * (P A).toReal ≤ (∫ ω, (psum d N ω)^4 ∂P) / x^2 := by
    rw [le_div_iff₀ hx2]
    have : x^2 * (P A).toReal ≤ (∫ ω, (psum d N ω)^4 ∂P) / (2 * x^2) + (P A).toReal * (x^2/2) := by
      linarith
    have e : (∫ ω, (psum d N ω)^4 ∂P) / (2 * x^2) * x^2 = (∫ ω, (psum d N ω)^4 ∂P) / 2 := by
      field_simp
    nlinarith
  rw [le_div_iff₀ hx2] at h6
  nlinarith


lemma IsMDS.psum_bound {c : ℝ} (hc : ∀ k, ∀ᵐ ω ∂P, |d k ω| ≤ c) (n : ℕ) :
    ∀ᵐ ω ∂P, |psum d n ω| ≤ (n+1) * c := by
  have : ∀ᵐ ω ∂P, ∀ k, |d k ω| ≤ c := ae_all_iff.2 hc
  filter_upwards [this] with ω hω
  unfold psum
  calc |∑ k ∈ range (n+1), d k ω| ≤ ∑ k ∈ range (n+1), |d k ω| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (n+1), c := sum_le_sum fun k _ => hω k
    _ = (n+1) * c := by simp

lemma pow4_le_of_abs_le {t c : ℝ} (h : |t| ≤ c) : t^4 ≤ c^4 := by
  have := pow_le_pow_left₀ (abs_nonneg t) h 4
  rwa [Even.pow_abs (by decide)] at this

lemma sq_le_of_abs_le {t c : ℝ} (h : |t| ≤ c) : t^2 ≤ c^2 := by
  have := pow_le_pow_left₀ (abs_nonneg t) h 2
  rwa [sq_abs] at this

lemma IsMDS.psum_pow_memLp (h : IsMDS ℱ P d) {c : ℝ} (hc : ∀ k, ∀ᵐ ω ∂P, |d k ω| ≤ c)
    (n j : ℕ) (p : ℝ≥0∞) : MemLp (fun ω => (psum d n ω)^j) p P := by
  refine MemLp.of_bound ((((h.psum_meas n).mono (ℱ.le n)).pow j).aestronglyMeasurable)
    (((n+1) * c)^j) ?_
  filter_upwards [IsMDS.psum_bound hc n] with ω hω
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hω j

lemma IsMDS.integral_sq_le (h : IsMDS ℱ P d) {c : ℝ} (hc : ∀ k, ∀ᵐ ω ∂P, |d k ω| ≤ c) (n : ℕ) :
    ∫ ω, (psum d n ω)^2 ∂P ≤ (n+1) * c^2 := by
  rw [h.integral_psum_sq n]
  calc ∑ k ∈ range (n+1), ∫ ω, (d k ω)^2 ∂P ≤ ∑ k ∈ range (n+1), c^2 := by
        refine sum_le_sum fun k _ => ?_
        calc ∫ ω, (d k ω)^2 ∂P ≤ ∫ ω, c^2 ∂P :=
              integral_mono_ae (h.memLp k).integrable_sq (integrable_const _)
                ((hc k).mono fun ω hω => sq_le_of_abs_le hω)
          _ = c^2 := by simp
    _ = (n+1) * c^2 := by simp

lemma IsMDS.integral_pow4_le (h : IsMDS ℱ P d) {c : ℝ} (hc : ∀ k, ∀ᵐ ω ∂P, |d k ω| ≤ c)
    (n : ℕ) : ∫ ω, (psum d n ω)^4 ∂P ≤ 4 * c^4 * (n+1)^2 := by
  have hc4 : 0 ≤ c^4 := by positivity
  induction n with
  | zero =>
    calc ∫ ω, (psum d 0 ω)^4 ∂P ≤ ∫ ω, c^4 ∂P :=
          integral_mono_ae (memLp_one_iff_integrable.1 (h.psum_pow_memLp hc 0 4 1))
            (integrable_const _) ((hc 0).mono fun ω hω => by
              have : psum d 0 ω = d 0 ω := by simp [psum]
              simp only []; rw [this]; exact pow4_le_of_abs_le hω)
      _ = c^4 := by simp
      _ ≤ 4 * c^4 * ((0:ℕ)+1)^2 := by push_cast; linarith
  | succ n ih =>
    set a := c^2 with ha
    have i4 : Integrable (fun ω => (psum d n ω)^4) P :=
      memLp_one_iff_integrable.1 (h.psum_pow_memLp hc n 4 1)
    have i4' : Integrable (fun ω => (psum d (n+1) ω)^4) P :=
      memLp_one_iff_integrable.1 (h.psum_pow_memLp hc (n+1) 4 1)
    have i2 : Integrable (fun ω => (psum d n ω)^2) P := (h.psum_memLp n).integrable_sq
    have i3 : Integrable (fun ω => (psum d n ω)^3 * d (n+1) ω) P :=
      (h.psum_pow_memLp hc n 3 2).integrable_mul (h.memLp (n+1))
    have h0 : ∫ ω, (psum d n ω)^3 * d (n+1) ω ∂P = 0 :=
      integral_mul_eq_zero (ℱ.le n) ((h.psum_meas n).pow 3) (h.psum_pow_memLp hc n 3 2)
        (h.memLp (n+1)) (h.cond n)
    have j1 : Integrable (fun ω => (psum d n ω)^4 + 4 * ((psum d n ω)^3 * d (n+1) ω)) P :=
      i4.add (i3.const_mul 4)
    have j2 : Integrable (fun ω => ((psum d n ω)^4 + 4 * ((psum d n ω)^3 * d (n+1) ω))
        + 8 * a * (psum d n ω)^2) P := j1.add (i2.const_mul _)
    have j3 : Integrable (fun ω => (((psum d n ω)^4 + 4 * ((psum d n ω)^3 * d (n+1) ω))
        + 8 * a * (psum d n ω)^2) + 3 * a^2) P := j2.add (integrable_const _)
    have key : ∫ ω, (psum d (n+1) ω)^4 ∂P ≤ ∫ ω, (((psum d n ω)^4
        + 4 * ((psum d n ω)^3 * d (n+1) ω)) + 8 * a * (psum d n ω)^2) + 3 * a^2 ∂P := by
      refine integral_mono_ae i4' j3 ?_
      filter_upwards [hc (n+1)] with ω hω
      have ht : (d (n+1) ω)^2 ≤ a := sq_le_of_abs_le hω
      rw [psum_succ]
      set s := psum d n ω
      set t := d (n+1) ω
      have ht0 : 0 ≤ t^2 := sq_nonneg t
      nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 ht), sq_nonneg (t * (s - t)),
        mul_le_mul ht ht ht0 (ht0.trans ht)]
    rw [integral_add j2 (integrable_const _), integral_add j1 (i2.const_mul _),
      integral_add i4 (i3.const_mul 4), integral_const_mul, integral_const_mul, h0] at key
    have hS2 := h.integral_sq_le hc n
    simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at key
    push_cast at ih ⊢
    have ha0 : 0 ≤ a := sq_nonneg c
    have e : c^4 = a^2 := by rw [ha]; ring
    rw [e] at ih ⊢
    nlinarith [mul_le_mul_of_nonneg_left hS2 (by positivity : (0:ℝ) ≤ 8 * a)]


/-! ### Truncation -/

noncomputable def gtr (K : ℝ) : ℝ → ℝ := fun x => if K < |x| then x else 0

lemma measurable_gtr (K : ℝ) : Measurable (gtr K) :=
  Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable) measurable_id
    measurable_const

noncomputable def trunc (D : ℕ → Ω → ℝ) (K : ℝ) (k : ℕ) : Ω → ℝ := fun ω => gtr K (D k ω)

noncomputable def bpart (D : ℕ → Ω → ℝ) (K : ℝ) (k : ℕ) : Ω → ℝ := fun ω => D k ω - trunc D K k ω

noncomputable def d1 (P : Measure Ω) (ℱ : Filtration ℕ m0) (D : ℕ → Ω → ℝ) (K : ℝ) : ℕ → Ω → ℝ
  | 0 => bpart D K 0
  | k + 1 => bpart D K (k + 1) - P[bpart D K (k + 1) | ℱ k]

noncomputable def d2 (P : Measure Ω) (ℱ : Filtration ℕ m0) (D : ℕ → Ω → ℝ) (K : ℝ) (k : ℕ) : Ω → ℝ :=
  D k - d1 P ℱ D K k

lemma abs_bpart_le (D : ℕ → Ω → ℝ) {K : ℝ} (hK : 0 ≤ K) (k : ℕ) (ω : Ω) :
    |bpart D K k ω| ≤ K := by
  simp only [bpart, trunc, gtr]
  split_ifs with h
  · simpa using hK
  · simpa using (not_lt.1 h)

lemma abs_trunc_le (D : ℕ → Ω → ℝ) (K : ℝ) (k : ℕ) (ω : Ω) :
    |trunc D K k ω| ≤ |D k ω| := by
  simp only [trunc, gtr]
  split_ifs with h
  · exact le_rfl
  · simp

section Trunc
variable {D : ℕ → Ω → ℝ} (hadapt : ∀ k, Measurable[ℱ k] (D k))
    (hL2 : ∀ k, MemLp (D k) 2 P)
include hadapt

lemma trunc_meas (K : ℝ) (k : ℕ) : StronglyMeasurable[ℱ k] (trunc D K k) :=
  ((measurable_gtr K).comp (hadapt k)).stronglyMeasurable

lemma bpart_meas (K : ℝ) (k : ℕ) : StronglyMeasurable[ℱ k] (bpart D K k) :=
  (hadapt k).stronglyMeasurable.sub (trunc_meas hadapt K k)

lemma bpart_memLp {K : ℝ} (hK : 0 ≤ K) (k : ℕ) : MemLp (bpart D K k) 2 P :=
  MemLp.of_bound ((bpart_meas hadapt K k).mono (ℱ.le k)).aestronglyMeasurable K
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_bpart_le D hK k ω)

include hL2

lemma trunc_memLp (K : ℝ) (k : ℕ) : MemLp (trunc D K k) 2 P :=
  (hL2 k).of_le ((trunc_meas hadapt K k).mono (ℱ.le k)).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      simp only [Real.norm_eq_abs]; exact abs_trunc_le D K k ω)

lemma isMDS_d1 {K : ℝ} (hK : 0 ≤ K) : IsMDS ℱ P (d1 P ℱ D K) where
  meas k := by
    cases k with
    | zero => exact bpart_meas hadapt K 0
    | succ k =>
      exact (bpart_meas hadapt K (k+1)).sub
        (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k)))
  memLp k := by
    cases k with
    | zero => exact bpart_memLp hadapt hK 0
    | succ k =>
      exact (bpart_memLp hadapt hK (k+1)).sub
        (MemLp.condExp one_le_two (bpart_memLp hadapt hK (k+1)))
  cond k := by
    have hB := (bpart_memLp (P := P) hadapt hK (k+1)).integrable one_le_two
    have h1 := condExp_sub hB (integrable_condExp (m := ℱ k) (f := bpart D K (k+1)) (μ := P)) (ℱ k)
    have h2 : P[P[bpart D K (k+1) | ℱ k] | ℱ k] = P[bpart D K (k+1) | ℱ k] :=
      condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp
    show P[bpart D K (k + 1) - P[bpart D K (k + 1) | ℱ k] | ℱ k] =ᵐ[P] 0
    filter_upwards [h1] with ω hω
    rw [hω, h2]; simp

lemma d1_bound {K : ℝ} (hK : 0 ≤ K) (k : ℕ) : ∀ᵐ ω ∂P, |d1 P ℱ D K k ω| ≤ 2 * K := by
  cases k with
  | zero => exact ae_of_all _ fun ω => (abs_bpart_le D hK 0 ω).trans (by linarith)
  | succ k =>
    have hb : ∀ᵐ ω ∂P, |bpart D K (k+1) ω| ≤ (K.toNNReal : ℝ) :=
      ae_of_all _ fun ω => by rw [Real.coe_toNNReal _ hK]; exact abs_bpart_le D hK (k+1) ω
    have := ae_bdd_condExp_of_ae_bdd (m := ℱ k) hb
    filter_upwards [this] with ω hω
    rw [Real.coe_toNNReal _ hK] at hω
    simp only [d1, Pi.sub_apply]
    have := abs_bpart_le D hK (k+1) ω
    calc |bpart D K (k + 1) ω - (P[bpart D K (k + 1)|ℱ k]) ω|
        ≤ |bpart D K (k + 1) ω| + |(P[bpart D K (k + 1)|ℱ k]) ω| := abs_sub _ _
      _ ≤ 2 * K := by linarith

lemma isMDS_d2 (hmds : ∀ k, P[D (k + 1) | ℱ k] =ᵐ[P] 0) {K : ℝ} (hK : 0 ≤ K) :
    IsMDS ℱ P (d2 P ℱ D K) where
  meas k := (hadapt k).stronglyMeasurable.sub ((isMDS_d1 hadapt hL2 hK).meas k)
  memLp k := (hL2 k).sub ((isMDS_d1 hadapt hL2 hK).memLp k)
  cond k := by
    have h1 := condExp_sub ((hL2 (k+1)).integrable one_le_two)
      (((isMDS_d1 hadapt hL2 hK).memLp (k+1)).integrable one_le_two) (ℱ k) (μ := P)
    filter_upwards [h1, hmds k, (isMDS_d1 hadapt hL2 hK).cond k] with ω hω h2 h3
    simp only [d2]
    rw [hω, Pi.sub_apply, h2, h3]; simp

lemma integral_trunc_sq (hident : ∀ k, IdentDistrib (D k) (D 0) P P) (K : ℝ) (k : ℕ) :
    ∫ ω, (trunc D K k ω)^2 ∂P = ∫ ω, (trunc D K 0 ω)^2 ∂P :=
  ((hident k).comp ((measurable_gtr K).pow_const 2)).integral_eq

lemma integral_d2_sq (hident : ∀ k, IdentDistrib (D k) (D 0) P P)
    (hmds : ∀ k, P[D (k + 1) | ℱ k] =ᵐ[P] 0) {K : ℝ} (hK : 0 ≤ K) (k : ℕ) :
    ∫ ω, (d2 P ℱ D K k ω)^2 ∂P ≤ ∫ ω, (trunc D K 0 ω)^2 ∂P := by
  cases k with
  | zero =>
    apply le_of_eq; congr 1; ext ω; simp [d2, d1, bpart]
  | succ k =>
    rw [← integral_trunc_sq hadapt hL2 hident K (k+1)]
    have hT := trunc_memLp hadapt hL2 K (k+1)
    have hB := (bpart_memLp (P := P) hadapt hK (k+1)).integrable one_le_two
    have e1 := condExp_sub ((hL2 (k+1)).integrable one_le_two) (hT.integrable one_le_two)
      (ℱ k) (μ := P)
    have e2 : ∫ ω, (d2 P ℱ D K (k+1) ω)^2 ∂P
        = ∫ ω, (trunc D K (k+1) ω - (P[trunc D K (k+1) | ℱ k]) ω)^2 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [e1, hmds k] with ω h1 h2
      have hbB : bpart D K (k+1) = D (k+1) - trunc D K (k+1) := rfl
      simp only [d2, d1, Pi.sub_apply]
      rw [hbB, h1]
      simp only [Pi.sub_apply]
      rw [h2]
      simp only [Pi.zero_apply]
      ring
    rw [e2]
    exact integral_sq_sub_condExp_le (ℱ.le k) hT

end Trunc

lemma tendsto_tau {D : ℕ → Ω → ℝ} (hL2 : MemLp (D 0) 2 P) :
    Tendsto (fun K : ℝ => ∫ ω, (trunc D K 0 ω)^2 ∂P) atTop (𝓝 0) := by
  have := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := P) (l := atTop)
    (F := fun K : ℝ => fun ω => (trunc D K 0 ω)^2) (f := fun _ => (0:ℝ))
    (fun ω => (D 0 ω)^2)
    (Eventually.of_forall fun K => ((((measurable_gtr K).comp_aemeasurable
      hL2.1.aemeasurable)).pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun K => ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.2 (abs_trunc_le D K 0 ω))
    hL2.integrable_sq
    (ae_of_all _ fun ω => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |D 0 ω|] with K hK
      simp [trunc, gtr, not_lt.2 hK])
  simpa using this

end EthierKurtz.SMI.MdsMaximalTailAux

open EthierKurtz.SMI.MdsMaximalTailAux in
theorem solution {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m0) (D : ℕ → Ω → ℝ) (hadapt : ∀ k, Measurable[ℱ k] (D k))
    (hL2 : ∀ k, MemLp (D k) 2 P) (hident : ∀ k, IdentDistrib (D k) (D 0) P P)
    (hmds : ∀ k, P[D (k + 1) | ℱ k] =ᵐ[P] 0) (hcent : ∫ ω, D 0 ω ∂P = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ l : ℝ, L ≤ l → ∀ N : ℕ, 0 < N →
      l ^ 2 * (P {ω | l * Real.sqrt N ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun j => |∑ k ∈ Finset.range j, D k ω|)}).toReal ≤ ε := by
  intro ε hε
  obtain ⟨K, hKτ, hK⟩ := (((tendsto_order.1 (tendsto_tau (P := P) (hL2 0))).2 (ε/8)
    (by positivity)).and (eventually_ge_atTop (0:ℝ))).exists
  set τ := ∫ ω, (trunc D K 0 ω)^2 ∂P with hτ
  have hτ0 : 0 ≤ τ := integral_nonneg fun ω => sq_nonneg _
  have h1 := isMDS_d1 (P := P) hadapt hL2 hK
  have h2 := isMDS_d2 hadapt hL2 hmds hK
  refine ⟨Real.sqrt (2048 * K^4 / ε) + 1, by positivity, ?_⟩
  intro l hl N hN
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hNpos : (0:ℝ) < ((N'+1 : ℕ) : ℝ) := by positivity
  set x := l * Real.sqrt ((N'+1 : ℕ) : ℝ) / 2 with hx
  have hx0 : 0 < x := by positivity
  have hx2 : x^2 = l^2 * ((N':ℝ)+1) / 4 := by
    rw [hx, div_pow, mul_pow, Real.sq_sqrt hNpos.le]; push_cast; ring
  set A1 := {ω | x^2 ≤ (Finset.range (N'+1)).sup' Finset.nonempty_range_add_one
    (fun k => (psum (d1 P ℱ D K) k ω)^2)}
  set A2 := {ω | x^2 ≤ (Finset.range (N'+1)).sup' Finset.nonempty_range_add_one
    (fun k => (psum (d2 P ℱ D K) k ω)^2)}
  have hsub : {ω | l * Real.sqrt ((N'+1 : ℕ) : ℝ) ≤ (Finset.range (N'+1 + 1)).sup'
      Finset.nonempty_range_add_one (fun j => |∑ k ∈ Finset.range j, D k ω|)} ⊆ A1 ∪ A2 := by
    intro ω hω
    obtain ⟨j, hj, hjω⟩ := (Finset.le_sup'_iff _).1 (Set.mem_setOf.1 hω)
    cases j with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, abs_zero] at hjω
      exact absurd hjω (not_le.2 (by positivity))
    | succ n =>
      have hn : n ∈ Finset.range (N'+1) := by
        simp only [Finset.mem_range] at hj ⊢; omega
      have hsplit : ∑ k ∈ Finset.range (n+1), D k ω
          = psum (d1 P ℱ D K) n ω + psum (d2 P ℱ D K) n ω := by
        simp only [psum, ← Finset.sum_add_distrib, d2, Pi.sub_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hsplit] at hjω
      have htri := abs_add_le (psum (d1 P ℱ D K) n ω) (psum (d2 P ℱ D K) n ω)
      by_cases hc : x ≤ |psum (d1 P ℱ D K) n ω|
      · left
        have := pow_le_pow_left₀ hx0.le hc 2
        rw [sq_abs] at this
        exact Finset.le_sup'_of_le (fun k => (psum (d1 P ℱ D K) k ω)^2) hn this
      · right
        have hc2 : x ≤ |psum (d2 P ℱ D K) n ω| := by linarith
        have := pow_le_pow_left₀ hx0.le hc2 2
        rw [sq_abs] at this
        exact Finset.le_sup'_of_le (fun k => (psum (d2 P ℱ D K) k ω)^2) hn this
  have hmeas : (P {ω | l * Real.sqrt ((N'+1 : ℕ) : ℝ) ≤ (Finset.range (N'+1 + 1)).sup'
      Finset.nonempty_range_add_one (fun j => |∑ k ∈ Finset.range j, D k ω|)}).toReal
      ≤ (P A1).toReal + (P A2).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))
  have hb1 := d1_bound (P := P) hadapt hL2 hK
  have b1 : (P A1).toReal ≤ 4 * (2 * K)^4 * ((N':ℝ)+1)^2 / x^4 :=
    (h1.maximal_L4 hx0 N'
      (memLp_one_iff_integrable.1 (h1.psum_pow_memLp hb1 N' 4 1))).trans
      (div_le_div_of_nonneg_right (h1.integral_pow4_le hb1 N') (by positivity))
  have b2' : ∫ ω, (psum (d2 P ℱ D K) N' ω)^2 ∂P ≤ ((N':ℝ)+1) * τ := by
    rw [h2.integral_psum_sq]
    calc ∑ k ∈ Finset.range (N'+1), ∫ ω, (d2 P ℱ D K k ω)^2 ∂P
        ≤ ∑ k ∈ Finset.range (N'+1), τ :=
          Finset.sum_le_sum fun k _ => integral_d2_sq hadapt hL2 hident hmds hK k
      _ = ((N':ℝ)+1) * τ := by simp
  have b2 : (P A2).toReal ≤ ((N':ℝ)+1) * τ / x^2 :=
    (h2.maximal_L2 hx0 N').trans (div_le_div_of_nonneg_right b2' (by positivity))
  have e1 : l^2 * (4 * (2 * K)^4 * ((N':ℝ)+1)^2 / x^4) = 1024 * K^4 / l^2 := by
    rw [show x^4 = (x^2)^2 by ring, hx2]; field_simp; ring
  have e2 : l^2 * (((N':ℝ)+1) * τ / x^2) = 4 * τ := by
    rw [hx2]; field_simp
  have hL : 1024 * K^4 / l^2 ≤ ε / 2 := by
    have hsq : Real.sqrt (2048 * K^4 / ε) ≤ l := by linarith
    have h3 : 2048 * K^4 / ε ≤ l^2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_le_iff₀ hε] at h3
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc l^2 * (P {ω | l * Real.sqrt ((N'+1 : ℕ) : ℝ) ≤ (Finset.range (N'+1 + 1)).sup'
      Finset.nonempty_range_add_one (fun j => |∑ k ∈ Finset.range j, D k ω|)}).toReal
      ≤ l^2 * ((P A1).toReal + (P A2).toReal) := mul_le_mul_of_nonneg_left hmeas (sq_nonneg _)
    _ ≤ l^2 * (4 * (2 * K)^4 * ((N':ℝ)+1)^2 / x^4 + ((N':ℝ)+1) * τ / x^2) := by gcongr
    _ = 1024 * K^4 / l^2 + 4 * τ := by rw [mul_add, e1, e2]
    _ ≤ ε := by linarith
