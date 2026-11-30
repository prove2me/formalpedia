-- Prove2me | solution 1 for RealExpSum.sign_alternation_of_card_zeros
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-29T00:43:25.846889+00:00
-- url     : https://prove2.me/submissions/4bfe97fb-64fe-4172-b4a7-141c0786ea7f

import Mathlib

/-!
This file is assembled from the modules
  P2M.SampQueryLB.BE.ExpSum
  P2M.SampQueryLB.BE.Signs
of a development library; each module is kept in a section of its own.
-/

-- ==================== P2M.SampQueryLB.BE.ExpSum ====================

section

/-!
# Real exponential sums: zeros and signs

Tools for the endpoint inequality of P. Borwein and T. Erdelyi, *Upper bounds for the derivative
of exponential sums*, Proc. Amer. Math. Soc. 123 (1995), 1481-1486, Theorem 1.

An exponential sum is `f(t) = Σ_{μ ∈ S} c(μ) e^{μ t}` with a finite set `S` of real exponents.

* `card_zeros_lt`: a sum with a nonzero coefficient has fewer distinct real zeros than terms
  (induction on the number of terms with Rolle's theorem, applied to `e^{-a t} f(t)`).
* `sign_structure`: a sum with `|S| - 1` distinct zeros has coefficients of alternating signs in
  the order of the exponents, and to the left of its zeros it has the sign of the coefficient of
  the least exponent (Descartes' rule of signs in the extremal case).
-/

open Filter

namespace SampQueryLB.Dev.BE

/-- The exponential sum with exponents `S` and coefficients `c`. -/
noncomputable def esum (S : Finset ℝ) (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ μ ∈ S, c μ * Real.exp (μ * t)

lemma hasDerivAt_esum (S : Finset ℝ) (c : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (esum S c) (esum S (fun μ => μ * c μ) t) t := by
  have h : ∀ μ ∈ S, HasDerivAt (fun x : ℝ => c μ * Real.exp (μ * x))
      (μ * c μ * Real.exp (μ * t)) t := by
    intro μ _
    have h1 : HasDerivAt (fun x : ℝ => μ * x) μ t := by
      simpa using (hasDerivAt_id t).const_mul μ
    have h2 := (h1.exp).const_mul (c μ)
    have e : c μ * (Real.exp (μ * t) * μ) = μ * c μ * Real.exp (μ * t) := by ring
    rw [e] at h2
    exact h2
  have hs := HasDerivAt.fun_sum h
  exact hs

lemma continuous_esum (S : Finset ℝ) (c : ℝ → ℝ) : Continuous (esum S c) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_esum S c t).continuousAt

lemma esum_insert {S : Finset ℝ} {a : ℝ} (ha : a ∉ S) (c : ℝ → ℝ) (t : ℝ) :
    esum (insert a S) c t = c a * Real.exp (a * t) + esum S c t := by
  unfold esum
  rw [Finset.sum_insert ha]

lemma esum_congr {S : Finset ℝ} {c c' : ℝ → ℝ} (h : ∀ μ ∈ S, c μ = c' μ) (t : ℝ) :
    esum S c t = esum S c' t :=
  Finset.sum_congr rfl fun μ hμ => by rw [h μ hμ]

/-- The derivative of `e^{-a t} f(t)`. -/
lemma hasDerivAt_twist (S : Finset ℝ) (c : ℝ → ℝ) (a t : ℝ) :
    HasDerivAt (fun x => Real.exp (-(a * x)) * esum S c x)
      (Real.exp (-(a * t)) * esum S (fun μ => (μ - a) * c μ) t) t := by
  have h1 : HasDerivAt (fun x : ℝ => -(a * x)) (-a) t := by
    have h := (hasDerivAt_id t).const_mul (-a)
    have e : (fun y : ℝ => -a * id y) = fun x => -(a * x) := by
      funext x
      simp
    rw [e, mul_one] at h
    exact h
  have h2 := (h1.exp).mul (hasDerivAt_esum S c t)
  have e : Real.exp (-(a * t)) * -a * esum S c t +
      Real.exp (-(a * t)) * esum S (fun μ => μ * c μ) t =
      Real.exp (-(a * t)) * esum S (fun μ => (μ - a) * c μ) t := by
    have e1 : esum S (fun μ => (μ - a) * c μ) t =
        esum S (fun μ => μ * c μ) t - a * esum S c t := by
      unfold esum
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      ring
    rw [e1]
    ring
  rw [e] at h2
  exact h2

/-! ## Rolle's theorem for finitely many zeros -/

/-- Between the points of a finite set of zeros of a differentiable function there are zeros of
the derivative, one fewer in number. -/
theorem rolle_finset {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (Z : Finset ℝ) :
    (∀ z ∈ Z, f z = 0) → Z.Nonempty →
      ∃ Z' : Finset ℝ, Z'.card + 1 = Z.card ∧ (∀ w ∈ Z', f' w = 0) ∧
        (∀ w ∈ Z', ∃ z ∈ Z, z < w) ∧ (∀ w ∈ Z', ∃ z ∈ Z, w < z) := by
  classical
  refine Finset.induction_on_max Z (fun _ h => absurd h Finset.not_nonempty_empty) ?_
  intro a Z0 ha ih hz _
  have haZ : a ∉ Z0 := fun h => lt_irrefl a (ha a h)
  by_cases h0 : Z0.Nonempty
  · obtain ⟨Z0', hcard, hder, hlo, hhi⟩ := ih (fun z hzm => hz z (Finset.mem_insert_of_mem hzm)) h0
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Z0.max' h0 := ⟨_, rfl⟩
    have hmZ : m ∈ Z0 := by
      rw [hm]
      exact Finset.max'_mem Z0 h0
    have hma : m < a := ha m hmZ
    have hfm : f m = 0 := hz m (Finset.mem_insert_of_mem hmZ)
    have hfa : f a = 0 := hz a (Finset.mem_insert_self a Z0)
    have hcont : ContinuousOn f (Set.Icc m a) := fun x _ => (hf x).continuousAt.continuousWithinAt
    obtain ⟨w, hw, hw0⟩ := exists_hasDerivAt_eq_zero hma hcont (by rw [hfm, hfa])
      (fun x _ => hf x)
    have hwZ : w ∉ Z0' := by
      intro hmem
      obtain ⟨z, hzZ, hwz⟩ := hhi w hmem
      have hzm : z ≤ m := by
        rw [hm]
        exact Finset.le_max' Z0 z hzZ
      exact lt_irrefl w (lt_of_lt_of_le hwz (le_trans hzm hw.1.le))
    refine ⟨insert w Z0', ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hwZ, Finset.card_insert_of_notMem haZ, hcard]
    · intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]
        exact hw0
      · exact hder x h
    · intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]
        exact ⟨m, Finset.mem_insert_of_mem hmZ, hw.1⟩
      · obtain ⟨z, hzZ, hzx⟩ := hlo x h
        exact ⟨z, Finset.mem_insert_of_mem hzZ, hzx⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]
        exact ⟨a, Finset.mem_insert_self a Z0, hw.2⟩
      · obtain ⟨z, hzZ, hzx⟩ := hhi x h
        exact ⟨z, Finset.mem_insert_of_mem hzZ, hzx⟩
  · have hZ0 : Z0 = ∅ := Finset.not_nonempty_iff_eq_empty.1 h0
    refine ⟨∅, ?_, fun w hw => absurd hw (Finset.notMem_empty w),
      fun w hw => absurd hw (Finset.notMem_empty w),
      fun w hw => absurd hw (Finset.notMem_empty w)⟩
    rw [hZ0]
    simp

/-! ## The number of zeros -/

/-- The zeros of the twisted derivative are zeros of a sum with one term fewer. -/
lemma esum_erase_coeff {S : Finset ℝ} {a : ℝ} (ha : a ∉ S) (c : ℝ → ℝ) (t : ℝ) :
    esum (insert a S) (fun μ => (μ - a) * c μ) t = esum S (fun μ => (μ - a) * c μ) t := by
  rw [esum_insert ha]
  simp

/-- **A nonzero exponential sum has fewer distinct zeros than terms.** -/
theorem card_zeros_lt (S : Finset ℝ) :
    ∀ (c : ℝ → ℝ) (Z : Finset ℝ), (∃ μ ∈ S, c μ ≠ 0) → (∀ z ∈ Z, esum S c z = 0) →
      Z.card < S.card := by
  classical
  refine Finset.induction_on S ?_ ?_
  · rintro c Z ⟨μ, hμ, -⟩ _
    exact absurd hμ (Finset.notMem_empty μ)
  · intro a S0 ha ih c Z hc hZ
    rw [Finset.card_insert_of_notMem ha]
    by_cases h0 : ∃ μ ∈ S0, c μ ≠ 0
    · by_cases hne : Z.Nonempty
      · have hF : ∀ x, HasDerivAt (fun x => Real.exp (-(a * x)) * esum (insert a S0) c x)
            (Real.exp (-(a * x)) * esum (insert a S0) (fun μ => (μ - a) * c μ) x) x := fun x =>
          hasDerivAt_twist (insert a S0) c a x
        obtain ⟨Z', hcard, hder, -, -⟩ := rolle_finset hF Z
          (fun z hz => by
            show Real.exp (-(a * z)) * esum (insert a S0) c z = 0
            rw [hZ z hz, mul_zero]) hne
        have hZ' : ∀ w ∈ Z', esum S0 (fun μ => (μ - a) * c μ) w = 0 := by
          intro w hw
          have h1 := hder w hw
          rw [esum_erase_coeff ha] at h1
          exact (mul_eq_zero.1 h1).resolve_left (Real.exp_pos _).ne'
        have hc1 : ∃ μ ∈ S0, (μ - a) * c μ ≠ 0 := by
          obtain ⟨μ, hμ, hcμ⟩ := h0
          refine ⟨μ, hμ, mul_ne_zero (sub_ne_zero.2 fun h => ha ?_) hcμ⟩
          rw [← h]
          exact hμ
        have h2 := ih (fun μ => (μ - a) * c μ) Z' hc1 hZ'
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
        simp
    · have hall : ∀ μ ∈ S0, c μ = 0 := fun μ hμ => by
        by_contra h
        exact h0 ⟨μ, hμ, h⟩
      have hca : c a ≠ 0 := by
        obtain ⟨μ, hμ, hcμ⟩ := hc
        rcases Finset.mem_insert.1 hμ with h | h
        · rw [← h]
          exact hcμ
        · exact absurd (hall μ h) hcμ
      have hZe : Z = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
        have h1 := hZ z hz
        rw [esum_insert ha] at h1
        have h2 : esum S0 c z = 0 := by
          unfold esum
          exact Finset.sum_eq_zero fun μ hμ => by rw [hall μ hμ, zero_mul]
        rw [h2, add_zero] at h1
        exact (mul_ne_zero hca (Real.exp_pos _).ne') h1
      rw [hZe]
      simp

/-! ## The extremal case -/

/-- The twisted sum tends to the coefficient of the least exponent at `-∞`. -/
lemma tendsto_twist {S0 : Finset ℝ} {a : ℝ} (ha : ∀ x ∈ S0, a < x) (c : ℝ → ℝ) :
    Tendsto (fun t => Real.exp (-(a * t)) * esum (insert a S0) c t) atBot (nhds (c a)) := by
  have haS : a ∉ S0 := fun h => lt_irrefl a (ha a h)
  have e : (fun t => Real.exp (-(a * t)) * esum (insert a S0) c t) =
      fun t => c a + ∑ μ ∈ S0, c μ * Real.exp ((μ - a) * t) := by
    funext t
    rw [esum_insert haS]
    unfold esum
    rw [mul_add, Finset.mul_sum]
    congr 1
    · rw [mul_comm, mul_assoc, ← Real.exp_add]
      have : a * t + -(a * t) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [mul_comm, mul_assoc, ← Real.exp_add]
      congr 2
      ring
  rw [e]
  have hsum : Tendsto (fun t => ∑ μ ∈ S0, c μ * Real.exp ((μ - a) * t)) atBot
      (nhds (∑ μ ∈ S0, c μ * 0)) := by
    refine tendsto_finset_sum S0 fun μ hμ => ?_
    have hpos : 0 < μ - a := sub_pos.2 (ha μ hμ)
    have h1 : Tendsto (fun t : ℝ => (μ - a) * t) atBot atBot :=
      Tendsto.const_mul_atBot hpos tendsto_id
    exact (Real.tendsto_exp_atBot.comp h1).const_mul (c μ)
  have h := tendsto_const_nhds (x := c a) (f := atBot (α := ℝ)) |>.add hsum
  simpa using h

/-- **The extremal case of Descartes' rule.** A sum with `|S| - 1` distinct zeros has
coefficients of alternating signs, and to the left of the zeros it has the sign of the
coefficient of the least exponent. -/
theorem sign_structure (S : Finset ℝ) :
    ∀ (c : ℝ → ℝ) (Z : Finset ℝ), (∃ μ ∈ S, c μ ≠ 0) → (∀ z ∈ Z, esum S c z = 0) →
      Z.card + 1 = S.card →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        (∀ μ ∈ S, 0 < ε * (-1) ^ (S.filter (fun ν => ν < μ)).card * c μ) ∧
        (∀ t, (∀ z ∈ Z, t < z) → 0 < ε * esum S c t) := by
  classical
  refine Finset.induction_on_min S ?_ ?_
  · rintro c Z ⟨μ, hμ, -⟩ _ _
    exact absurd hμ (Finset.notMem_empty μ)
  · intro a S0 ha ih c Z hc hZ hcard
    have haS : a ∉ S0 := fun h => lt_irrefl a (ha a h)
    rw [Finset.card_insert_of_notMem haS] at hcard
    have hZcard : Z.card = S0.card := by omega
    have hfa : (Finset.filter (fun ν => ν < a) (insert a S0)).card = 0 := by
      rw [Finset.card_eq_zero]
      refine Finset.eq_empty_of_forall_notMem fun ν hν => ?_
      obtain ⟨hmem, hlt⟩ := Finset.mem_filter.1 hν
      rcases Finset.mem_insert.1 hmem with h | h
      · rw [h] at hlt
        exact lt_irrefl a hlt
      · exact lt_irrefl a (lt_trans (ha ν h) hlt)
    by_cases hS0 : S0.Nonempty
    · have hZne : Z.Nonempty := by
        rw [← Finset.card_pos, hZcard]
        exact Finset.card_pos.2 hS0
      -- some coefficient above `a` is nonzero
      have h0 : ∃ μ ∈ S0, c μ ≠ 0 := by
        by_contra hno
        have hall : ∀ μ ∈ S0, c μ = 0 := fun μ hμ => by
          by_contra h
          exact hno ⟨μ, hμ, h⟩
        have hca : c a ≠ 0 := by
          obtain ⟨μ, hμ, hcμ⟩ := hc
          rcases Finset.mem_insert.1 hμ with h | h
          · rw [← h]
            exact hcμ
          · exact absurd (hall μ h) hcμ
        obtain ⟨z, hz⟩ := hZne
        have h1 := hZ z hz
        rw [esum_insert haS] at h1
        have h2 : esum S0 c z = 0 := by
          unfold esum
          exact Finset.sum_eq_zero fun μ hμ => by rw [hall μ hμ, zero_mul]
        rw [h2, add_zero] at h1
        exact (mul_ne_zero hca (Real.exp_pos _).ne') h1
      have hF : ∀ x, HasDerivAt (fun x => Real.exp (-(a * x)) * esum (insert a S0) c x)
          (Real.exp (-(a * x)) * esum (insert a S0) (fun μ => (μ - a) * c μ) x) x := fun x =>
        hasDerivAt_twist (insert a S0) c a x
      obtain ⟨Z', hcard', hder, hlo, -⟩ := rolle_finset hF Z
        (fun z hz => by
          show Real.exp (-(a * z)) * esum (insert a S0) c z = 0
          rw [hZ z hz, mul_zero]) hZne
      have hZ' : ∀ w ∈ Z', esum S0 (fun μ => (μ - a) * c μ) w = 0 := by
        intro w hw
        have h1 := hder w hw
        rw [esum_erase_coeff haS] at h1
        exact (mul_eq_zero.1 h1).resolve_left (Real.exp_pos _).ne'
      have hc1 : ∃ μ ∈ S0, (μ - a) * c μ ≠ 0 := by
        obtain ⟨μ, hμ, hcμ⟩ := h0
        exact ⟨μ, hμ, mul_ne_zero (sub_pos.2 (ha μ hμ)).ne' hcμ⟩
      obtain ⟨ε1, hε1, hsign1, hleft1⟩ := ih (fun μ => (μ - a) * c μ) Z' hc1 hZ' (by omega)
      have hε1sq : ε1 * ε1 = 1 := by
        rcases hε1 with h | h <;> rw [h] <;> norm_num
      -- the sign of the sum to the left of its zeros
      have hleft : ∀ t, (∀ z ∈ Z, t < z) → 0 < -ε1 * esum (insert a S0) c t := by
        intro t ht
        obtain ⟨z1, hz1⟩ : ∃ z1 : ℝ, z1 = Z.min' hZne := ⟨_, rfl⟩
        have hz1Z : z1 ∈ Z := by
          rw [hz1]
          exact Finset.min'_mem Z hZne
        have htz : t < z1 := ht z1 hz1Z
        have hcont : ContinuousOn (fun x => Real.exp (-(a * x)) * esum (insert a S0) c x)
            (Set.Icc t z1) := fun x _ => (hF x).continuousAt.continuousWithinAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
          (fun x => Real.exp (-(a * x)) * esum (insert a S0) c x)
          (fun x => Real.exp (-(a * x)) * esum (insert a S0) (fun μ => (μ - a) * c μ) x)
          htz hcont (fun x _ => hF x)
        have hξlt : ∀ w ∈ Z', ξ < w := by
          intro w hw
          obtain ⟨z, hzZ, hzw⟩ := hlo w hw
          have hz1z : z1 ≤ z := by
            rw [hz1]
            exact Finset.min'_le Z z hzZ
          exact lt_of_lt_of_le hξ.2 (le_trans hz1z hzw.le)
        have hpos := hleft1 ξ hξlt
        rw [esum_erase_coeff haS] at hslope
        have hzero : esum (insert a S0) c z1 = 0 := hZ z1 hz1Z
        simp only [hzero, mul_zero, zero_sub] at hslope
        have hexpξ := Real.exp_pos (-(a * ξ))
        have hexpt := Real.exp_pos (-(a * t))
        have hzt : 0 < z1 - t := sub_pos.2 htz
        -- `ε1 * F'(ξ) > 0` and `F'(ξ) = -F(t) / (z1 - t)`
        have h1 : 0 < ε1 * (Real.exp (-(a * ξ)) * esum S0 (fun μ => (μ - a) * c μ) ξ) := by
          have e : ε1 * (Real.exp (-(a * ξ)) * esum S0 (fun μ => (μ - a) * c μ) ξ) =
              Real.exp (-(a * ξ)) * (ε1 * esum S0 (fun μ => (μ - a) * c μ) ξ) := by ring
          rw [e]
          exact mul_pos hexpξ hpos
        rw [hslope] at h1
        have h2 : 0 < ε1 * -(Real.exp (-(a * t)) * esum (insert a S0) c t) := by
          have e : ε1 * (-(Real.exp (-(a * t)) * esum (insert a S0) c t) / (z1 - t)) =
              ε1 * -(Real.exp (-(a * t)) * esum (insert a S0) c t) / (z1 - t) := by ring
          rw [e] at h1
          exact (div_pos_iff_of_pos_right hzt).1 h1
        have e2 : ε1 * -(Real.exp (-(a * t)) * esum (insert a S0) c t) =
            Real.exp (-(a * t)) * (-ε1 * esum (insert a S0) c t) := by ring
        rw [e2] at h2
        exact (pos_iff_pos_of_mul_pos h2).1 hexpt
      -- the coefficient of the least exponent
      have hca0 : c a ≠ 0 := by
        intro hca
        have hZ0 : ∀ z ∈ Z, esum S0 c z = 0 := by
          intro z hz
          have h1 := hZ z hz
          rw [esum_insert haS, hca, zero_mul, zero_add] at h1
          exact h1
        have h1 := card_zeros_lt S0 c Z h0 hZ0
        omega
      have hca : 0 < -ε1 * c a := by
        have hlim := (tendsto_twist ha c).const_mul (-ε1)
        obtain ⟨z1, hz1⟩ : ∃ z1 : ℝ, z1 = Z.min' hZne := ⟨_, rfl⟩
        have hev : ∀ᶠ t in atBot,
            0 ≤ -ε1 * (Real.exp (-(a * t)) * esum (insert a S0) c t) := by
          filter_upwards [eventually_lt_atBot z1] with t ht
          have h1 := hleft t fun z hz => lt_of_lt_of_le ht (by
            rw [hz1]
            exact Finset.min'_le Z z hz)
          have e : -ε1 * (Real.exp (-(a * t)) * esum (insert a S0) c t) =
              Real.exp (-(a * t)) * (-ε1 * esum (insert a S0) c t) := by ring
          rw [e]
          exact (mul_pos (Real.exp_pos _) h1).le
        have hge : 0 ≤ -ε1 * c a := ge_of_tendsto hlim hev
        refine lt_of_le_of_ne hge fun h => ?_
        have hε1ne : ε1 ≠ 0 := by
          rcases hε1 with h' | h' <;> rw [h'] <;> norm_num
        rcases mul_eq_zero.1 h.symm with h' | h'
        · exact hε1ne (neg_eq_zero.1 h')
        · exact hca0 h'
      refine ⟨-ε1, ?_, ?_, hleft⟩
      · rcases hε1 with h | h
        · right
          rw [h]
        · left
          rw [h]
          norm_num
      · intro μ hμ
        rcases Finset.mem_insert.1 hμ with h | h
        · rw [h, hfa, pow_zero, mul_one]
          exact hca
        · have hfμ : (Finset.filter (fun ν => ν < μ) (insert a S0)).card =
              (Finset.filter (fun ν => ν < μ) S0).card + 1 := by
            rw [Finset.filter_insert, if_pos (ha μ h)]
            exact Finset.card_insert_of_notMem fun hmem => haS (Finset.mem_filter.1 hmem).1
          rw [hfμ, pow_succ]
          have h1 := hsign1 μ h
          have hpos : 0 < μ - a := sub_pos.2 (ha μ h)
          have e : ε1 * (-1) ^ (Finset.filter (fun ν => ν < μ) S0).card * ((μ - a) * c μ) =
              (μ - a) * (-ε1 * ((-1) ^ (Finset.filter (fun ν => ν < μ) S0).card * -1) * c μ) := by
            ring
          rw [e] at h1
          exact (pos_iff_pos_of_mul_pos h1).1 hpos
    · -- a single term
      have hS0e : S0 = ∅ := Finset.not_nonempty_iff_eq_empty.1 hS0
      have hZe : Z = ∅ := by
        rw [← Finset.card_eq_zero, hZcard, hS0e]
        rfl
      have hca : c a ≠ 0 := by
        obtain ⟨μ, hμ, hcμ⟩ := hc
        rw [hS0e] at hμ
        rw [Finset.mem_insert] at hμ
        rcases hμ with h | h
        · rw [← h]
          exact hcμ
        · exact absurd h (Finset.notMem_empty μ)
      have hval : ∀ t, esum (insert a S0) c t = c a * Real.exp (a * t) := by
        intro t
        rw [esum_insert haS, hS0e]
        unfold esum
        simp
      rcases lt_or_gt_of_ne hca with hneg | hpos
      · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
        · intro μ hμ
          rw [hS0e] at hμ
          have hμa : μ = a := by simpa using hμ
          rw [hμa, hfa, pow_zero, mul_one]
          linarith
        · intro t _
          rw [hval]
          have := mul_pos (neg_pos.2 hneg) (Real.exp_pos (a * t))
          linarith
      · refine ⟨1, Or.inl rfl, ?_, ?_⟩
        · intro μ hμ
          rw [hS0e] at hμ
          have hμa : μ = a := by simpa using hμ
          rw [hμa, hfa, pow_zero, mul_one, one_mul]
          exact hpos
        · intro t _
          rw [hval, one_mul]
          exact mul_pos hpos (Real.exp_pos _)

end SampQueryLB.Dev.BE

end

-- ==================== P2M.SampQueryLB.BE.Signs ====================

section

/-!
# The sign structure of an exponential sum with the largest number of zeros, indexed form

`sign_structure` of `P2M.SampQueryLB.BE.ExpSum` is stated for sums over a finite set of
exponents. Here the same statement is given for exponents `lam 0 < lam 1 < ... < lam (n - 1)`
listed in increasing order: if `f(t) = Σ_j c_j e^{lam_j t}` is not the zero sum and has `n - 1`
distinct real zeros, then the coefficients alternate in sign, and to the left of the zeros `f`
has the sign of `c_0`.

This is the extremal case of Descartes' rule of signs for Dirichlet polynomials (Laguerre; see
G. J. O. Jameson, *Counting zeros of generalized polynomials: Descartes' rule of signs and
Laguerre's extensions*, Math. Gazette 90, no. 518 (2006), 223-234, Theorem 3.1): the number of
zeros is at most the number of sign changes of the coefficients, which is at most `n - 1`.
-/

namespace SampQueryLB.Dev.BE

/-- **Alternation of the coefficients in the extremal case.** -/
theorem sign_alternation {n : ℕ} (lam c : Fin n → ℝ) (hlam : StrictMono lam)
    (hc : ∃ j, c j ≠ 0) (Z : Finset ℝ)
    (hZ : ∀ z ∈ Z, ∑ j, c j * Real.exp (lam j * z) = 0) (hcard : Z.card + 1 = n) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (∀ j : Fin n, 0 < ε * (-1) ^ (j : ℕ) * c j) ∧
      ∀ t : ℝ, (∀ z ∈ Z, t < z) → 0 < ε * ∑ j, c j * Real.exp (lam j * t) := by
  classical
  have hinj : Function.Injective lam := hlam.injective
  -- the sum over the set of exponents, with the coefficients extended by zero
  have hsum : ∀ t : ℝ, esum (Finset.univ.image lam) (Function.extend lam c 0) t =
      ∑ j, c j * Real.exp (lam j * t) := by
    intro t
    unfold esum
    rw [Finset.sum_image (fun i _ j _ h => hinj h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hinj.extend_apply]
  have hcardS : (Finset.univ.image lam).card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨j0, hj0⟩ := hc
  have hne : ∃ μ ∈ Finset.univ.image lam, Function.extend lam c 0 μ ≠ 0 := by
    refine ⟨lam j0, Finset.mem_image_of_mem lam (Finset.mem_univ j0), ?_⟩
    rw [hinj.extend_apply]
    exact hj0
  obtain ⟨ε, hε, hsign, hleft⟩ := sign_structure (Finset.univ.image lam)
    (Function.extend lam c 0) Z hne (fun z hz => by rw [hsum]; exact hZ z hz)
    (by rw [hcardS]; exact hcard)
  refine ⟨ε, hε, fun j => ?_, fun t ht => ?_⟩
  · have h := hsign (lam j) (Finset.mem_image_of_mem lam (Finset.mem_univ j))
    rw [hinj.extend_apply] at h
    have hcount : ((Finset.univ.image lam).filter (fun ν => ν < lam j)).card = (j : ℕ) := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
      have e : (Finset.univ.filter fun i : Fin n => lam i < lam j) = Finset.Iio j := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
        exact hlam.lt_iff_lt
      rw [e, Fin.card_Iio]
    rw [hcount] at h
    exact h
  · have h := hleft t ht
    rw [hsum] at h
    exact h

end SampQueryLB.Dev.BE

end

-- ==================== the statement ====================

section


theorem solution {n : ℕ} (lam c : Fin n → ℝ) (hlam : StrictMono lam)
    (hc : ∃ j, c j ≠ 0) (Z : Finset ℝ)
    (hZ : ∀ z ∈ Z, ∑ j, c j * Real.exp (lam j * z) = 0) (hcard : Z.card + 1 = n) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (∀ j : Fin n, 0 < ε * (-1) ^ (j : ℕ) * c j) ∧
      ∀ t : ℝ, (∀ z ∈ Z, t < z) → 0 < ε * ∑ j, c j * Real.exp (lam j * t) :=
  SampQueryLB.Dev.BE.sign_alternation lam c hlam hc Z hZ hcard

end
