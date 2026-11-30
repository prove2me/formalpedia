-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.eq_5_6_separation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:12.683834+00:00
-- url     : https://prove2.me/submissions/09d74834-b3fc-4352-bdb2-0398935a6bc0

import Theorems.hex_f3.hex_ca.Thm_IdentityTesting39_ExactRadius_eq_3_scaling
import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open IdentityTesting39.ExactRadius
open Filter Topology
open scoped BigOperators

namespace SEPAux

lemma T_zero (s : ℝ) (hs : 0 ≤ s) : triangularCost 0 s = s := by
  unfold triangularCost
  rcases hs.eq_or_lt with h | h
  · subst h; simp
  · have : s ≠ 0 := h.ne'
    field_simp
    ring

lemma Phi_zero (s : ℝ) (hs : 0 ≤ s) : collisionCost 0 s = s := by
  unfold collisionCost
  rcases hs.eq_or_lt with h | h
  · subst h; simp
  · have : s ≠ 0 := h.ne'
    have h2 : (0:ℝ)^2 + s = s := by ring
    rw [h2]; field_simp

lemma mg_eq (q r : ℝ) (hq : 0 < q) (hr : 0 ≤ r) :
    meanGradient q r = (r - q) * (r + 3*q) / (r+q)^2 := by
  unfold meanGradient
  rw [if_neg hq.ne']
  have : r + q ≠ 0 := by linarith
  field_simp
  ring

lemma qg_eq (q w : ℝ) (hq : 0 < q) :
    quadraticGradient q w = w * (2*q^2 + w) / (q^2+w)^2 := by
  unfold quadraticGradient; rw [if_neg hq.ne']

lemma hasDeriv_T (q r h : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hrh : 0 ≤ r + h) :
    HasDerivWithinAt (fun t => triangularCost q (r + t*h)) (meanGradient q r * h)
      (Set.Icc 0 1) 0 := by
  rcases hq.eq_or_lt with h0 | hpos
  · subst h0
    have key : ∀ t ∈ Set.Icc (0:ℝ) 1, triangularCost 0 (r + t*h) = r + t*h := by
      intro t ht
      apply T_zero
      nlinarith [ht.1, ht.2]
    have hd : HasDerivAt (fun t : ℝ => r + t*h) h 0 := (hasDerivAt_mul_const (x := (0:ℝ)) h).const_add r
    have : meanGradient 0 r * h = h := by simp [meanGradient]
    rw [this]
    exact hd.hasDerivWithinAt.congr key (key 0 ⟨le_refl _, zero_le_one⟩)
  · have hne : r + 0*h + q ≠ 0 := by
      have : 0 < r + 0*h + q := by linarith
      exact this.ne'
    have h1 : HasDerivAt (fun t : ℝ => (r + t*h - q)^2) (2 * (r + 0*h - q) * h) 0 := by
      have := (((hasDerivAt_mul_const (x := (0:ℝ)) h).const_add r).sub_const q).fun_pow 2
      exact this.congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun t : ℝ => r + t*h + q) h 0 :=
      ((hasDerivAt_mul_const (x := (0:ℝ)) h).const_add r).add_const q
    have h3 := (h1.div h2 hne).hasDerivWithinAt (s := Set.Icc 0 1)
    refine h3.congr_deriv ?_
    rw [mg_eq q r hpos hr]
    have : r + q ≠ 0 := by linarith
    field_simp
    ring

lemma hasDeriv_Phi (q w k : ℝ) (hq : 0 ≤ q) (hw : 0 ≤ w) (hwk : 0 ≤ w + k) :
    HasDerivWithinAt (fun t => collisionCost q (w + t*k)) (quadraticGradient q w * k)
      (Set.Icc 0 1) 0 := by
  rcases hq.eq_or_lt with h0 | hpos
  · subst h0
    have key : ∀ t ∈ Set.Icc (0:ℝ) 1, collisionCost 0 (w + t*k) = w + t*k := by
      intro t ht
      apply Phi_zero
      nlinarith [ht.1, ht.2]
    have hd : HasDerivAt (fun t : ℝ => w + t*k) k 0 := (hasDerivAt_mul_const (x := (0:ℝ)) k).const_add w
    have : quadraticGradient 0 w * k = k := by simp [quadraticGradient]
    rw [this]
    exact hd.hasDerivWithinAt.congr key (key 0 ⟨le_refl _, zero_le_one⟩)
  · have hne : q^2 + (w + 0*k) ≠ 0 := by
      have : 0 < q^2 + (w + 0*k) := by have := pow_pos hpos 2; linarith
      exact this.ne'
    have h1 : HasDerivAt (fun t : ℝ => (w + t*k)^2) (2 * (w + 0*k) * k) 0 := by
      have := ((hasDerivAt_mul_const (x := (0:ℝ)) k).const_add w).fun_pow 2
      exact this.congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun t : ℝ => q^2 + (w + t*k)) k 0 :=
      ((hasDerivAt_mul_const (x := (0:ℝ)) k).const_add w).const_add (q^2)
    have h3 := (h1.div h2 hne).hasDerivWithinAt (s := Set.Icc 0 1)
    refine h3.congr_deriv ?_
    rw [qg_eq q w hpos]
    have : q^2 + w ≠ 0 := by have := pow_pos hpos 2; linarith
    field_simp
    ring

lemma nebot : (𝓝[Set.Ioc (0:ℝ) 1] 0).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)

lemma ev_lt_of_deriv_neg {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivWithinAt f f' (Set.Icc 0 1) 0)
    (hneg : f' < 0) : ∀ᶠ t in 𝓝[Set.Ioc (0:ℝ) 1] 0, f t < f 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Icc_sdiff_left] at hf
  filter_upwards [hf.eventually (Iio_mem_nhds hneg), eventually_mem_nhdsWithin] with t ht htI
  rw [slope_def_field] at ht
  have htp : 0 < t - 0 := by simp; exact htI.1
  by_contra hc
  push Not at hc
  have : 0 ≤ (f t - f 0) / (t - 0) := div_nonneg (by linarith) htp.le
  linarith

lemma ev_lt_of_cont {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivWithinAt f f' (Set.Icc 0 1) 0)
    {J : ℝ} (h : f 0 < J) : ∀ᶠ t in 𝓝[Set.Ioc (0:ℝ) 1] 0, f t < J :=
  (hf.continuousWithinAt.mono Set.Ioc_subset_Icc_self).eventually (Iio_mem_nhds h)

lemma a_bounds (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    -3 ≤ meanGradient q r ∧ meanGradient q r ≤ 1 := by
  rcases hq.eq_or_lt with h0 | hpos
  · subst h0; simp [meanGradient]; norm_num
  · unfold meanGradient; rw [if_neg hpos.ne']
    have hs : 0 < (r+q)^2 := by positivity
    have h1 : 0 ≤ 4*q^2/(r+q)^2 := by positivity
    have h2 : 4*q^2/(r+q)^2 ≤ 4 := by
      rw [div_le_iff₀ hs]; nlinarith
    constructor <;> linarith

lemma b_bounds (q w : ℝ) (hq : 0 ≤ q) (hw : 0 ≤ w) :
    0 ≤ quadraticGradient q w ∧ quadraticGradient q w ≤ 1 := by
  rcases hq.eq_or_lt with h0 | hpos
  · subst h0; simp [quadraticGradient]
  · rw [qg_eq q w hpos]
    have hs : 0 < (q^2+w)^2 := by have := pow_pos hpos 2; positivity
    constructor
    · positivity
    · rw [div_le_iff₀ hs]; nlinarith [sq_nonneg (q^2)]

lemma qa2 (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    q * (meanGradient q r)^2 ≤ 9 * triangularCost q r := by
  rcases hq.eq_or_lt with h0 | hpos
  · subst h0; simp only [zero_mul]
    rw [T_zero r hr]; linarith
  · rw [mg_eq q r hpos hr]
    unfold triangularCost
    have hs : 0 < r + q := by linarith
    have key : q * (r + 3*q)^2 ≤ 9 * (r+q)^3 := by
      have h1 : (r + 3*q)^2 ≤ 9*(r+q)^2 := by nlinarith
      have h2 : q ≤ r + q := by linarith
      calc q * (r + 3*q)^2 ≤ (r+q) * (9*(r+q)^2) :=
            mul_le_mul h2 h1 (sq_nonneg _) hs.le
        _ = 9*(r+q)^3 := by ring
    have e1 : q * ((r - q) * (r + 3*q) / (r+q)^2)^2
        = (r-q)^2 * (q * (r+3*q)^2 / (r+q)^4) := by field_simp
    have e2 : 9 * ((r - q)^2 / (r + q)) = (r-q)^2 * (9 / (r+q)) := by field_simp
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [div_le_div_iff₀ (by positivity) hs]
    nlinarith [key, hs]

lemma q2b2 (q w : ℝ) (hq : 0 ≤ q) (hw : 0 ≤ w) :
    q^2 * (quadraticGradient q w)^2 ≤ 4 * collisionCost q w := by
  rcases hq.eq_or_lt with h0 | hpos
  · subst h0; rw [Phi_zero w hw]; simp; linarith
  · rw [qg_eq q w hpos]
    unfold collisionCost
    have hs : 0 < q^2 + w := by have := pow_pos hpos 2; linarith
    have key : q^2 * (2*q^2 + w)^2 ≤ 4 * (q^2+w)^3 := by
      have h1 : (2*q^2 + w)^2 ≤ 4*(q^2+w)^2 := by nlinarith
      have h2 : q^2 ≤ q^2 + w := by linarith
      calc q^2 * (2*q^2 + w)^2 ≤ (q^2+w) * (4*(q^2+w)^2) :=
            mul_le_mul h2 h1 (sq_nonneg _) hs.le
        _ = 4*(q^2+w)^3 := by ring
    have e1 : q^2 * (w * (2*q^2 + w) / (q^2+w)^2)^2
        = w^2 * (q^2 * (2*q^2 + w)^2 / (q^2+w)^4) := by field_simp
    have e2 : 4 * (w^2 / (q^2 + w)) = w^2 * (4 / (q^2+w)) := by field_simp
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [div_le_div_iff₀ (by positivity) hs]
    nlinarith [key, hs]

lemma T_le (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    triangularCost q r ≤ meanGradient q r * (r - q) := by
  rcases hq.eq_or_lt with h0 | hpos
  · subst h0; rw [T_zero r hr]; simp [meanGradient]
  · rw [mg_eq q r hpos hr]
    unfold triangularCost
    have hs : 0 < r + q := by linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hs (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (r-q)) hs.le, mul_nonneg (mul_nonneg (sq_nonneg (r-q)) hs.le) hpos.le,
      sq_nonneg (r-q)]

lemma Phi_le (q w : ℝ) (hq : 0 ≤ q) (hw : 0 ≤ w) :
    collisionCost q w ≤ quadraticGradient q w * w := by
  rcases hq.eq_or_lt with h0 | hpos
  · subst h0; rw [Phi_zero w hw]; simp [quadraticGradient]
  · rw [qg_eq q w hpos]
    unfold collisionCost
    have hs : 0 < q^2 + w := by have := pow_pos hpos 2; linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hs (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg w) hs.le) (sq_nonneg q)]

end SEPAux

open SEPAux

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (ε n : ℝ) (B : Branch ι)
    (hq : ProbabilityVector q) (hε : StrictRadius q ε) (hn : 0 < n)
    (hregime : InRegime q B)
    (hfeas : (feasibleMoments q ε B).Nonempty) (hJ : 0 < programValue q ε n B) :
    ∃ x : MomentFamily ι, ∃ θ : ℝ, SeparatingOptimizer q ε n B x θ ∧
      (∀ i, -3 ≤ aVector q x i ∧ aVector q x i ≤ 1 ∧
        0 ≤ bVector q B x i ∧ bVector q B x i ≤ 1) ∧
      n*(∑ i, q i*(aVector q x i)^2) ≤ 9*programValue q ε n B ∧
      n^2*(∑ i, (q i)^2*(bVector q B x i)^2) ≤ 4*programValue q ε n B ∧
      meanCost q x ≤ ∑ i, aVector q x i*(x i 0-q i) ∧
      quadraticCost q B x ≤ ∑ i, bVector q B x i*x i 1 ∧
      θ*n*meanCost q x + (1-θ)*n^2*quadraticCost q B x = programValue q ε n B ∧
      ∀ p, ProbabilityVector p → deterministicTuple q p B ∈ feasibleMoments q ε B →
        programValue q ε n B ≤
          θ*n*(∑ i, aVector q x i*(p i-q i)) +
          (1-θ)*n^2*(∑ i, bVector q B x i*(p i-q i)^2) ∧
        (programValue q ε n B ≤ n*(∑ i, aVector q x i*(p i-q i)) ∨
          programValue q ε n B ≤ n^2*(∑ i, bVector q B x i*(p i-q i)^2)) := by
  obtain ⟨_, hconv, _, hall⟩ := eq_3_scaling.2.1 ι q ε B hq hε hregime hfeas
  obtain ⟨⟨x, hxK, hxobj⟩, -, -⟩ := hall n hn
  set K := feasibleMoments q ε B with hK
  set J := programValue q ε n B with hJdef
  set I := quadraticCoords B with hI
  have hq0 : ∀ i, 0 ≤ q i := hq.1
  have hr0 : ∀ y ∈ K, ∀ i, 0 ≤ y i 0 := fun y hy => hy.2.1
  have hw0 : ∀ y ∈ K, ∀ i ∈ I, 0 ≤ y i 1 := by
    intro y hy i hi
    obtain ⟨μ, -, -, -, hw, -⟩ := hy.1 i hi
    rw [hw]; exact MeasureTheory.integral_nonneg (fun u => sq_nonneg _)
  have hT0 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ triangularCost a b :=
    fun a b ha hb => div_nonneg (sq_nonneg _) (by linarith)
  have hobj_nonneg : ∀ y ∈ K, 0 ≤ objective q B n y := by
    intro y hy
    exact le_trans (mul_nonneg hn.le (Finset.sum_nonneg fun i _ => hT0 _ _ (hq0 i) (hr0 y hy i)))
      (le_max_left _ _)
  have hJle : ∀ y ∈ K, J ≤ objective q B n y := fun y hy =>
    csInf_le ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact hobj_nonneg z hz⟩ ⟨y, hy, rfl⟩
  set a := aVector q x with ha
  set b := bVector q B x with hb
  have hb_out : ∀ i, i ∉ I → b i = 0 := by
    intro i hi; simp [hb, bVector, ← hI, hi]
  have hb_in : ∀ i ∈ I, b i = quadraticGradient (q i) (x i 1) := by
    intro i hi; simp [hb, bVector, ← hI, hi]
  have hsumb : ∀ f : ι → ℝ, ∑ i, b i * f i = ∑ i ∈ I, quadraticGradient (q i) (x i 1) * f i := by
    intro f
    rw [← Finset.sum_subset (Finset.subset_univ I)]
    · exact Finset.sum_congr rfl fun i hi => by rw [hb_in i hi]
    · intro i _ hi; rw [hb_out i hi, zero_mul]
  set D1 : MomentFamily ι → ℝ := fun y => n * ∑ i, a i * (y i 0 - x i 0) with hD1
  set D2 : MomentFamily ι → ℝ := fun y => n^2 * ∑ i, b i * (y i 1 - x i 1) with hD2
  have hJmax : max (n * meanCost q x) (n^2 * quadraticCost q B x) = J := hxobj
  have hM_le : n * meanCost q x ≤ J := hJmax ▸ le_max_left _ _
  have hC_le : n^2 * quadraticCost q B x ≤ J := hJmax ▸ le_max_right _ _
  -- first-order condition
  have hfoc : ∀ y ∈ K, (n * meanCost q x = J ∧ 0 ≤ D1 y) ∨
      (n^2 * quadraticCost q B x = J ∧ 0 ≤ D2 y) := by
    intro y hy
    set xt : ℝ → MomentFamily ι := fun t i j => x i j + t * (y i j - x i j) with hxt
    have hx0 : xt 0 = x := by funext i j; simp [hxt]
    have hxtK : ∀ t ∈ Set.Icc (0:ℝ) 1, xt t ∈ K := by
      intro t ht
      have := hconv hxK hy (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring)
      convert this using 1
      funext i j; simp [hxt]; ring
    have hd1 : HasDerivWithinAt (fun t => n * meanCost q (xt t)) (D1 y) (Set.Icc 0 1) 0 := by
      have h : ∀ i ∈ (Finset.univ : Finset ι), HasDerivWithinAt
          (fun t => triangularCost (q i) (x i 0 + t * (y i 0 - x i 0)))
          (meanGradient (q i) (x i 0) * (y i 0 - x i 0)) (Set.Icc 0 1) 0 := fun i _ =>
        hasDeriv_T _ _ _ (hq0 i) (hr0 x hxK i) (by have := hr0 y hy i; linarith)
      exact (HasDerivWithinAt.fun_sum h).const_mul n
    have hd2 : HasDerivWithinAt (fun t => n^2 * quadraticCost q B (xt t)) (D2 y)
        (Set.Icc 0 1) 0 := by
      have h : ∀ i ∈ I, HasDerivWithinAt
          (fun t => collisionCost (q i) (x i 1 + t * (y i 1 - x i 1)))
          (quadraticGradient (q i) (x i 1) * (y i 1 - x i 1)) (Set.Icc 0 1) 0 := fun i hi =>
        hasDeriv_Phi _ _ _ (hq0 i) (hw0 x hxK i hi) (by have := hw0 y hy i hi; linarith)
      have := (HasDerivWithinAt.fun_sum h).const_mul (n^2)
      refine this.congr_deriv ?_
      simp only [hD2]; rw [hsumb]
    by_contra hcon
    push Not at hcon
    have := nebot
    have e1 : ∀ᶠ t in 𝓝[Set.Ioc (0:ℝ) 1] 0, n * meanCost q (xt t) < J := by
      by_cases h1 : n * meanCost q x = J
      · have := ev_lt_of_deriv_neg hd1 (hcon.1 h1)
        simpa [hx0, h1] using this
      · have hlt : n * meanCost q x < J := lt_of_le_of_ne hM_le h1
        exact ev_lt_of_cont hd1 (by simpa [hx0] using hlt)
    have e2 : ∀ᶠ t in 𝓝[Set.Ioc (0:ℝ) 1] 0, n^2 * quadraticCost q B (xt t) < J := by
      by_cases h2 : n^2 * quadraticCost q B x = J
      · have := ev_lt_of_deriv_neg hd2 (hcon.2 h2)
        simpa [hx0, h2] using this
      · have hlt : n^2 * quadraticCost q B x < J := lt_of_le_of_ne hC_le h2
        exact ev_lt_of_cont hd2 (by simpa [hx0] using hlt)
    obtain ⟨t, ht1, ht2, htI⟩ := (e1.and (e2.and eventually_mem_nhdsWithin)).exists
    have hge := hJle (xt t) (hxtK t (Set.Ioc_subset_Icc_self htI))
    have hlt : objective q B n (xt t) < J := max_lt ht1 ht2
    linarith
  -- the multiplier
  obtain ⟨θ, hθ01, hθ1, hθ2, hVI⟩ : ∃ θ : ℝ, θ ∈ Set.Icc (0:ℝ) 1 ∧
      (n * meanCost q x ≠ J → θ = 0) ∧ (n^2 * quadraticCost q B x ≠ J → θ = 1) ∧
      ∀ y ∈ K, 0 ≤ θ * D1 y + (1-θ) * D2 y := by
    by_cases h1 : n * meanCost q x = J
    · by_cases h2 : n^2 * quadraticCost q B x = J
      · let S : Set (ℝ × ℝ) := (fun y => (D1 y, D2 y)) '' K
        have hSconv : Convex ℝ S := by
          rintro _ ⟨y1, hy1, rfl⟩ _ ⟨y2, hy2, rfl⟩ s t hs ht hst
          refine ⟨s • y1 + t • y2, hconv hy1 hy2 hs ht hst, ?_⟩
          refine Prod.ext ?_ ?_
          · show n * ∑ i, a i * ((s • y1 + t • y2) i 0 - x i 0) =
              s * (n * ∑ i, a i * (y1 i 0 - x i 0)) + t * (n * ∑ i, a i * (y2 i 0 - x i 0))
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by linear_combination (n * a i * x i 0) * hst
          · show n^2 * ∑ i, b i * ((s • y1 + t • y2) i 1 - x i 1) =
              s * (n^2 * ∑ i, b i * (y1 i 1 - x i 1)) + t * (n^2 * ∑ i, b i * (y2 i 1 - x i 1))
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by
              linear_combination (n^2 * b i * x i 1) * hst
        let N : Set (ℝ × ℝ) := Set.Iio 0 ×ˢ Set.Iio 0
        have hNconv : Convex ℝ N := (convex_Iio 0).prod (convex_Iio 0)
        have hNopen : IsOpen N := isOpen_Iio.prod isOpen_Iio
        have hdisj : Disjoint N S := by
          rw [Set.disjoint_left]
          rintro p ⟨hp1, hp2⟩ ⟨y, hy, rfl⟩
          rcases hfoc y hy with h | h
          · exact absurd h.2 (not_le.mpr hp1)
          · exact absurd h.2 (not_le.mpr hp2)
        obtain ⟨f, u, hfN, hfS⟩ := geometric_hahn_banach_open hNconv hNopen hSconv hdisj
        set α := f (1, 0) with hα
        set β := f (0, 1) with hβ
        have hf : ∀ p : ℝ × ℝ, f p = α * p.1 + β * p.2 := by
          intro p
          have : p = p.1 • ((1:ℝ), (0:ℝ)) + p.2 • ((0:ℝ), (1:ℝ)) := by ext <;> simp
          conv_lhs => rw [this]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
        have h0S : ((0:ℝ), (0:ℝ)) ∈ S := ⟨x, hxK, by simp [hD1, hD2]⟩
        have hu0 : u ≤ 0 := by have := hfS _ h0S; rw [hf] at this; simpa using this
        have hab : 0 < α + β := by
          have := hfN (-1, -1) ⟨by norm_num, by norm_num⟩
          rw [hf] at this; simp at this; linarith
        have hu0' : 0 ≤ u := by
          by_contra hneg; push Not at hneg
          have hm : u / (α + β) < 0 := div_neg_of_neg_of_pos hneg hab
          have := hfN (u/(α+β), u/(α+β)) ⟨hm, hm⟩
          rw [hf] at this
          have e : α * (u / (α + β)) + β * (u / (α + β)) = u := by field_simp
          simp only at this
          linarith
        have hαn : 0 ≤ α := by
          by_contra hneg; push Not at hneg
          have ht : 0 < (|β| + |u| + 1) / (-α) := div_pos (by positivity) (by linarith)
          have := hfN (-((|β| + |u| + 1) / (-α)), -1) ⟨by simp; linarith, by norm_num⟩
          rw [hf] at this
          have e : α * (-((|β| + |u| + 1) / (-α))) = |β| + |u| + 1 := by
            have : α ≠ 0 := hneg.ne
            field_simp
          simp only at this
          linarith [le_abs_self β, neg_abs_le u]
        have hβn : 0 ≤ β := by
          by_contra hneg; push Not at hneg
          have ht : 0 < (|α| + |u| + 1) / (-β) := div_pos (by positivity) (by linarith)
          have := hfN (-1, -((|α| + |u| + 1) / (-β))) ⟨by norm_num, by simp; linarith⟩
          rw [hf] at this
          have e : β * (-((|α| + |u| + 1) / (-β))) = |α| + |u| + 1 := by
            have : β ≠ 0 := hneg.ne
            field_simp
          simp only at this
          linarith [le_abs_self α, neg_abs_le u]
        refine ⟨α / (α + β), ⟨div_nonneg hαn hab.le, (div_le_one hab).2 (by linarith)⟩,
          fun h => absurd h1 h, fun h => absurd h2 h, ?_⟩
        intro y hy
        have := hfS _ ⟨y, hy, rfl⟩
        rw [hf] at this
        simp only at this
        have e : 1 - α / (α + β) = β / (α + β) := by field_simp; ring
        rw [e, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        exact div_nonneg (by linarith) hab.le
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun h => absurd h1 h, fun _ => rfl, ?_⟩
        intro y hy
        rcases hfoc y hy with h | h
        · simp; linarith [h.2]
        · exact absurd h.1 h2
    · have h2 : n^2 * quadraticCost q B x = J := by
        rcases max_choice (n * meanCost q x) (n^2 * quadraticCost q B x) with h | h
        · exact absurd (h ▸ hJmax) h1
        · exact h ▸ hJmax
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl, fun h => absurd h2 h, ?_⟩
      intro y hy
      rcases hfoc y hy with h | h
      · exact absurd h.1 h1
      · simp; linarith [h.2]
  have hθ0 : 0 ≤ θ := hθ01.1
  have hθ1' : 0 ≤ 1 - θ := by linarith [hθ01.2]
  -- scalar facts
  have hab_bd : ∀ i, -3 ≤ a i ∧ a i ≤ 1 ∧ 0 ≤ b i ∧ b i ≤ 1 := by
    intro i
    obtain ⟨h1, h2⟩ := a_bounds (q i) (x i 0) (hq0 i) (hr0 x hxK i)
    by_cases hi : i ∈ I
    · obtain ⟨h3, h4⟩ := b_bounds (q i) (x i 1) (hq0 i) (hw0 x hxK i hi)
      rw [hb_in i hi]; exact ⟨h1, h2, h3, h4⟩
    · rw [hb_out i hi]; exact ⟨h1, h2, le_rfl, zero_le_one⟩
  have hMa : meanCost q x ≤ ∑ i, a i * (x i 0 - q i) :=
    Finset.sum_le_sum fun i _ => T_le (q i) (x i 0) (hq0 i) (hr0 x hxK i)
  have hCb : quadraticCost q B x ≤ ∑ i, b i * x i 1 := by
    rw [hsumb]
    exact Finset.sum_le_sum fun i hi => Phi_le (q i) (x i 1) (hq0 i) (hw0 x hxK i hi)
  have hEq : θ*n*meanCost q x + (1-θ)*n^2*quadraticCost q B x = J := by
    by_cases h1 : n * meanCost q x = J
    · by_cases h2 : n^2 * quadraticCost q B x = J
      · linear_combination θ * h1 + (1 - θ) * h2
      · rw [hθ2 h2]; linear_combination h1
    · have h2 : n^2 * quadraticCost q B x = J := by
        rcases max_choice (n * meanCost q x) (n^2 * quadraticCost q B x) with h | h
        · exact absurd (h ▸ hJmax) h1
        · exact h ▸ hJmax
      rw [hθ1 h1]; linear_combination h2
  refine ⟨x, θ, ⟨hxK, hxobj, hθ01, hθ1, hθ2, ?_⟩, hab_bd, ?_, ?_, hMa, hCb, hEq, ?_⟩
  · intro y hy
    have := hVI y hy
    simp only [hD1, hD2] at this
    linarith [show θ * (n * ∑ i, a i * (y i 0 - x i 0)) = θ*n*(∑ i, a i * (y i 0 - x i 0)) by ring,
      show (1-θ) * (n^2 * ∑ i, b i * (y i 1 - x i 1)) = (1-θ)*n^2*(∑ i, b i * (y i 1 - x i 1)) by ring]
  · have : ∑ i, q i * (a i)^2 ≤ 9 * meanCost q x := by
      rw [meanCost, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => qa2 (q i) (x i 0) (hq0 i) (hr0 x hxK i)
    nlinarith
  · have : ∑ i, (q i)^2 * (b i)^2 ≤ 4 * quadraticCost q B x := by
      have e : ∑ i, (q i)^2 * (b i)^2 = ∑ i ∈ I, (q i)^2 * (quadraticGradient (q i) (x i 1))^2 := by
        rw [← Finset.sum_subset (Finset.subset_univ I)]
        · exact Finset.sum_congr rfl fun i hi => by rw [hb_in i hi]
        · intro i _ hi; rw [hb_out i hi]; ring
      rw [e, quadraticCost, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => q2b2 (q i) (x i 1) (hq0 i) (hw0 x hxK i hi)
    nlinarith
  · intro p hp hyK
    set y := deterministicTuple q p B with hy
    have hy0 : ∀ i, y i 0 = p i := by intro i; simp [hy, deterministicTuple]
    have hy1 : ∀ i, b i * y i 1 = b i * (p i - q i)^2 := by
      intro i
      by_cases hi : i ∈ I
      · have : y i 1 = (p i - q i)^2 := by simp [hy, deterministicTuple, ← hI, hi]
        rw [this]
      · rw [hb_out i hi]; ring
    have hVy := hVI y hyK
    simp only [hD1, hD2] at hVy
    have s1 : ∑ i, a i * (p i - q i) = ∑ i, a i * (y i 0 - x i 0) + ∑ i, a i * (x i 0 - q i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hy0]; ring
    have s2 : ∑ i, b i * (p i - q i)^2 = ∑ i, b i * (y i 1 - x i 1) + ∑ i, b i * x i 1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← hy1 i]; ring
    have hn2 : 0 ≤ n^2 := sq_nonneg n
    have key : J ≤ θ*n*(∑ i, a i * (p i - q i)) + (1-θ)*n^2*(∑ i, b i * (p i - q i)^2) := by
      rw [s1, s2]
      have m1 : θ*n*meanCost q x ≤ θ*n*∑ i, a i * (x i 0 - q i) :=
        mul_le_mul_of_nonneg_left hMa (mul_nonneg hθ0 hn.le)
      have m2 : (1-θ)*n^2*quadraticCost q B x ≤ (1-θ)*n^2*∑ i, b i * x i 1 :=
        mul_le_mul_of_nonneg_left hCb (mul_nonneg hθ1' hn2)
      nlinarith
    refine ⟨key, ?_⟩
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2⟩ := hc
    rcases hθ0.eq_or_lt with h0 | h0
    · rw [← h0] at key; linarith
    · have : θ * (n * ∑ i, a i * (p i - q i)) < θ * J := mul_lt_mul_of_pos_left c1 h0
      have : (1-θ) * (n^2 * ∑ i, b i * (p i - q i)^2) ≤ (1-θ) * J :=
        mul_le_mul_of_nonneg_left c2.le hθ1'
      nlinarith
