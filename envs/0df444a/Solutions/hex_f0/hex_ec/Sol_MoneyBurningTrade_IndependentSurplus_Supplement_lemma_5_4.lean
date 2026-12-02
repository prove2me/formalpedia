-- Prove2me | solution 1 for MoneyBurningTrade.IndependentSurplus.Supplement.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T14:28:46.523905+00:00
-- url     : https://prove2.me/submissions/43044b03-dfcc-496e-95d1-b0611e0e2e4e

import Mathlib
import Definitions.hex_6e.hex_2e.Def_MoneyBurningTrade_IndependentSurplus_Supplement_ExponentialLaws
import Definitions.hex_45.hex_7e.Def_MoneyBurningTrade_IndependentSurplus_IsDSIC
import Definitions.hex_6e.hex_45.Def_MoneyBurningTrade_IndependentSurplus_IsIR
import Definitions.hex_ae.hex_a2.Def_MoneyBurningTrade_IndependentSurplus_IsWBB

/-!
Proof plan (paper, Appendix A.10):
1. Lemma 3.6 (pointwise, from DSIC + IR + WBB): for `v, v + r ∈ [0,t]`,
   `∫_0^r x(v,v+s) ds + ∫_0^r x(v+s,v+r) ds ≤ r x(v,v+r)`  (`envelope` + Myerson-type bounds).
2. Integrate over `v` and swap (Fubini): `r A(r) ≥ 2 B(r) - r²`, `B(r) = ∫_0^r A`.
3. `G = B/u²` is absolutely continuous, `G' ≥ -1/u` a.e., so `B(r) ≤ r² (1/2 + log t)` for `r ≥ 1`.
4. Integration by parts: `∫ r e^{-r} A = t e^{-t} B(t) + ∫ (r-1) e^{-r} B(r)` and
   `∫_1^t (r³ - r²) e^{-r} = 11/e - (t³+2t²+4t+4)e^{-t}`.
-/

open MeasureTheory Set

set_option autoImplicit false

namespace Sol_MBT_5_4

/-- If `g` is monotone and `W` grows at least like `g` at left endpoints, then `∫ g ≤ ΔW`. -/
lemma envelope (g W : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hmono : MonotoneOn g (Icc a b))
    (hlo : ∀ z ∈ Icc a b, ∀ z' ∈ Icc a b, z ≤ z' → (z' - z) * g z ≤ W z' - W z) :
    ∫ z in a..b, g z ≤ W b - W a := by
  have key : ∀ N : ℕ, 0 < N →
      -((b - a) / N * (g b - g a)) ≤ W b - W a - ∫ z in a..b, g z := by
    intro N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    set δ := (b - a) / N with hδ
    have hδ0 : 0 ≤ δ := div_nonneg (by linarith) hNr.le
    set z : ℕ → ℝ := fun k => a + k * δ with hz
    have hzmem : ∀ k, k ≤ N → z k ∈ Icc a b := by
      intro k hk
      have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
      refine ⟨by simp only [hz]; nlinarith, ?_⟩
      simp only [hz]
      have : (k : ℝ) * δ ≤ N * δ := mul_le_mul_of_nonneg_right hk' hδ0
      have hNδ : (N : ℝ) * δ = b - a := by rw [hδ]; field_simp
      linarith
    have hzs : ∀ k, z (k + 1) = z k + δ := by intro k; simp only [hz]; push_cast; ring
    have hint : ∀ k < N, IntervalIntegrable g volume (z k) (z (k + 1)) := by
      intro k hk
      apply MonotoneOn.intervalIntegrable
      rw [uIcc_of_le (by rw [hzs]; linarith)]
      exact hmono.mono (Icc_subset_Icc (hzmem k hk.le).1 (hzmem (k + 1) hk).2)
    have hterm : ∀ k ∈ Finset.range N,
        -(δ * (g (z (k + 1)) - g (z k))) ≤
          (W (z (k + 1)) - W (z k)) - ∫ y in z k..z (k + 1), g y := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      have hm0 := hzmem k hk'.le
      have hm1 := hzmem (k + 1) hk'
      have h1 := hlo (z k) hm0 (z (k + 1)) hm1 (by rw [hzs]; linarith)
      have h2 : ∫ y in z k..z (k + 1), g y ≤ ∫ y in z k..z (k + 1), g (z (k + 1)) := by
        apply intervalIntegral.integral_mono_on (by rw [hzs]; linarith) (hint k hk')
          intervalIntegrable_const
        intro y hy
        exact hmono ⟨le_trans hm0.1 hy.1, le_trans hy.2 hm1.2⟩ hm1 hy.2
      rw [intervalIntegral.integral_const, smul_eq_mul, hzs] at h2
      rw [hzs] at h1 ⊢
      have : z k + δ - z k = δ := by ring
      rw [this] at h1 h2
      nlinarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => W (z k)),
      intervalIntegral.sum_integral_adjacent_intervals hint, Finset.sum_neg_distrib,
      ← Finset.mul_sum, Finset.sum_range_sub (fun k => g (z k))] at hsum
    have hz0 : z 0 = a := by simp [hz]
    have hzN : z N = b := by
      simp only [hz, hδ]; field_simp; ring
    rw [hz0, hzN] at hsum
    exact hsum
  have hgab : 0 ≤ g b - g a := sub_nonneg.2 (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  by_contra hcon
  push Not at hcon
  set D := W b - W a - ∫ z in a..b, g z with hD
  have hDneg : D < 0 := by rw [hD]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) * (g b - g a) / (-D))
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (mul_nonneg (by linarith) hgab)
    (by linarith)) hN
  have k := key N (by exact_mod_cast hNpos)
  rw [div_lt_iff₀ (by linarith)] at hN
  have : (b - a) / N * (g b - g a) = (b - a) * (g b - g a) / N := by ring
  rw [this] at k
  have h3 : (b - a) * (g b - g a) / N < -D := by
    rw [div_lt_iff₀ hNpos]; linarith
  linarith

/-- Antitone version: if `g` is antitone and `W z - W z' ≥ (z' - z) g z'`, then
`∫ g ≤ W a - W b`. -/
lemma envelope_anti (g W : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hanti : AntitoneOn g (Icc a b))
    (hlo : ∀ z ∈ Icc a b, ∀ z' ∈ Icc a b, z ≤ z' → (z' - z) * g z' ≤ W z - W z') :
    ∫ z in a..b, g z ≤ W a - W b := by
  have h := envelope (fun w => g (-w)) (fun w => W (-w)) (-b) (-a) (by linarith) ?_ ?_
  · have e : ∫ w in -b..-a, g (-w) = ∫ z in a..b, g z := by
      rw [intervalIntegral.integral_comp_neg]; simp
    rw [e] at h; simpa using h
  · intro w hw w' hw' hww'
    exact hanti ⟨by linarith [hw'.2], by linarith [hw'.1]⟩ ⟨by linarith [hw.2], by linarith [hw.1]⟩
      (by linarith)
  · intro w hw w' hw' hww'
    have := hlo (-w') ⟨by linarith [hw'.2], by linarith [hw'.1]⟩ (-w)
      ⟨by linarith [hw.2], by linarith [hw.1]⟩ (by linarith)
    have e : -w - -w' = w' - w := by ring
    rw [e] at this
    exact this

/-- Bounded measurable functions are interval integrable. -/
lemma ii_of_bdd (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) (a b : ℝ) :
    IntervalIntegrable g volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hg.aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa [Real.norm_eq_abs] using hC x))

/-- Fubini on a box for bounded measurable functions, with interval integrals. -/
lemma swap_box (F : ℝ → ℝ → ℝ) (hF : Measurable (Function.uncurry F)) (C : ℝ)
    (hC : ∀ v s, |F v s| ≤ C) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ v in (0 : ℝ)..a, ∫ s in (0 : ℝ)..b, F v s = ∫ s in (0 : ℝ)..b, ∫ v in (0 : ℝ)..a, F v s := by
  simp only [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hb]
  apply integral_integral_swap
  refine Integrable.mono' (integrable_const C) hF.aestronglyMeasurable ?_
  exact ae_of_all _ (fun p => by rw [Real.norm_eq_abs]; exact hC p.1 p.2)

lemma meas_inner (F : ℝ → ℝ → ℝ) (hF : Measurable (Function.uncurry F)) (b : ℝ) :
    Measurable (fun v => ∫ s in (0 : ℝ)..b, F v s) := by
  have h1 : Measurable (fun v => ∫ s, F v s ∂(volume.restrict (Ioc 0 b))) :=
    (hF.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc 0 b))).measurable
  have h2 : Measurable (fun v => ∫ s, F v s ∂(volume.restrict (Ioc b 0))) :=
    (hF.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc b 0))).measurable
  have : (fun v => ∫ s in (0 : ℝ)..b, F v s) =
      fun v => (∫ s, F v s ∂(volume.restrict (Ioc 0 b))) -
        ∫ s, F v s ∂(volume.restrict (Ioc b 0)) := by
    funext v; rfl
  rw [this]; exact h1.sub h2

lemma abs_inner_le (F : ℝ → ℝ → ℝ) (C : ℝ) (hC : ∀ v s, |F v s| ≤ C) (b : ℝ) (hb : 0 ≤ b)
    (v : ℝ) : |∫ s in (0 : ℝ)..b, F v s| ≤ C * b := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b) (C := C)
    (f := fun s => F v s) (fun s _ => by simpa [Real.norm_eq_abs] using hC v s)
  simpa [Real.norm_eq_abs, abs_of_nonneg hb] using this

open MoneyBurningTrade.IndependentSurplus in
/-- Lemma 3.6 of the paper, along a diagonal segment. -/
lemma lemma36 (t : ℝ) (M : SecondBestBT.Mechanism) (X : ℝ × ℝ → ℝ)
    (hX : ∀ a b, a ∈ Icc 0 t → b ∈ Icc 0 t → X (a, b) = M.x (a, b))
    (hdsic : IsDSIC (Icc 0 t) M) (hir : IsIR (Icc 0 t) M) (hwbb : IsWBB (Icc 0 t) M)
    (v r : ℝ) (hv : 0 ≤ v) (hr : 0 ≤ r) (hvr : v + r ≤ t) :
    (∫ s in (0 : ℝ)..r, X (v, v + s)) + (∫ s in (0 : ℝ)..r, X (v + s, v + r)) ≤
      r * X (v, v + r) := by
  have mem : ∀ z ∈ Icc v (v + r), z ∈ Icc (0 : ℝ) t :=
    fun z hz => ⟨le_trans hv hz.1, le_trans hz.2 hvr⟩
  have hvT : v ∈ Icc (0 : ℝ) t := mem v ⟨le_rfl, by linarith⟩
  have hbT : v + r ∈ Icc (0 : ℝ) t := mem (v + r) ⟨by linarith, le_rfl⟩
  have e1 : ∫ s in (0 : ℝ)..r, X (v, v + s) = ∫ z in v..v + r, X (v, z) := by
    have := intervalIntegral.integral_comp_add_left (fun z => X (v, z)) v (a := 0) (b := r)
    simpa using this
  have e2 : ∫ s in (0 : ℝ)..r, X (v + s, v + r) = ∫ z in v..v + r, X (z, v + r) := by
    have := intervalIntegral.integral_comp_add_left (fun z => X (z, v + r)) v (a := 0) (b := r)
    simpa using this
  rw [e1, e2]
  have hB := envelope (fun z => X (v, z)) (fun z => z * M.x (v, z) - M.pB (v, z)) v (v + r)
    (by linarith) ?_ ?_
  rotate_left
  · intro z hz z' hz' hzz'
    simp only
    rw [hX _ _ hvT (mem z hz), hX _ _ hvT (mem z' hz')]
    have d1 := hdsic.1 z' (mem z' hz') z (mem z hz) v hvT
    have d2 := hdsic.1 z (mem z hz) z' (mem z' hz') v hvT
    rcases eq_or_lt_of_le hzz' with h | h
    · rw [h]
    · nlinarith
  · intro z hz z' hz' _
    rw [hX _ _ hvT (mem z hz)]
    have d1 := hdsic.1 z' (mem z' hz') z (mem z hz) v hvT
    linarith
  have hS := envelope_anti (fun z => X (z, v + r))
    (fun z => M.pS (z, v + r) - z * M.x (z, v + r)) v (v + r) (by linarith) ?_ ?_
  rotate_left
  · intro z hz z' hz' hzz'
    simp only
    rw [hX _ _ (mem z hz) hbT, hX _ _ (mem z' hz') hbT]
    have e1 := hdsic.2 z (mem z hz) z' (mem z' hz') (v + r) hbT
    have e2 := hdsic.2 z' (mem z' hz') z (mem z hz) (v + r) hbT
    rcases eq_or_lt_of_le hzz' with h | h
    · rw [h]
    · nlinarith
  · intro z hz z' hz' _
    rw [hX _ _ (mem z' hz') hbT]
    have e1 := hdsic.2 z (mem z hz) z' (mem z' hz') (v + r) hbT
    linarith
  have i1 := (hir v hvT v hvT).1
  have i2 := (hir (v + r) hbT (v + r) hbT).2
  have w := hwbb v hvT (v + r) hbT
  rw [hX _ _ hvT hbT]
  linarith

/-- The analytic core: from Lemma 3.6 along diagonals to inequality (26). -/
noncomputable def Am (X : ℝ × ℝ → ℝ) (t s : ℝ) : ℝ := ∫ v in (0 : ℝ)..(t - s), X (v, v + s)

lemma analytic (t : ℝ) (ht : 1 ≤ t) (X : ℝ × ℝ → ℝ) (hXm : Measurable X)
    (hX0 : ∀ p, 0 ≤ X p) (hX1 : ∀ p, X p ≤ 1)
    (h36 : ∀ v r, 0 ≤ v → 0 ≤ r → v + r ≤ t →
      (∫ s in (0 : ℝ)..r, X (v, v + s)) + (∫ s in (0 : ℝ)..r, X (v + s, v + r)) ≤
        r * X (v, v + r)) :
    ∫ r in (0 : ℝ)..t, r * Real.exp (-r) * Am X t r ≤
      1 + 11 / Real.exp 1 * (1 / 2 + Real.log t) := by
  have hXa : ∀ p, |X p| ≤ 1 := fun p => abs_le.2 ⟨by linarith [hX0 p], hX1 p⟩
  have hdiag : ∀ s : ℝ, Measurable (fun v => X (v, v + s)) := fun s => hXm.comp (by fun_prop)
  have hdiagI : ∀ s a b : ℝ, IntervalIntegrable (fun v => X (v, v + s)) volume a b :=
    fun s a b => ii_of_bdd _ (hdiag s) 1 (fun v => hXa _) a b
  -- basic bounds on A
  have hA0 : ∀ s, s ≤ t → 0 ≤ Am X t s := fun s hs =>
    intervalIntegral.integral_nonneg (by linarith) (fun v _ => hX0 _)
  have hA1 : ∀ s, s ≤ t → Am X t s ≤ t - s := by
    intro s hs
    have := intervalIntegral.integral_mono_on (by linarith) (hdiagI s 0 (t - s))
      (intervalIntegrable_const (c := (1 : ℝ))) (fun v _ => hX1 (v, v + s))
    simpa [Am] using this
  -- measurability / integrability of A on [0, t]
  set F : ℝ → ℝ → ℝ := fun s v => if v ≤ t - s then X (v, v + s) else 0 with hF
  have hFm : Measurable (Function.uncurry F) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ t - p.1} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    exact Measurable.ite hset (hXm.comp (by fun_prop)) measurable_const
  have hFa : ∀ s v, |F s v| ≤ 1 := by
    intro s v; simp only [hF]; split_ifs
    · exact hXa _
    · simp
  have hAeq : ∀ s ∈ Icc (0 : ℝ) t, Am X t s = ∫ v in (0 : ℝ)..t, F s v := by
    intro s hs
    have hFi : ∀ a b, IntervalIntegrable (F s) volume a b := fun a b =>
      ii_of_bdd _ (hFm.comp (by fun_prop : Measurable fun v : ℝ => (s, v))) 1 (hFa s) a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hFi 0 (t - s)) (hFi (t - s) t)]
    have h1 : ∫ v in (0 : ℝ)..(t - s), F s v = Am X t s := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (by linarith [hs.2])] at hv
      simp [hF, hv.2]
    have h2 : ∫ v in (t - s)..t, F s v = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
      · simp
      · refine ae_of_all _ (fun v hv => ?_)
        rw [uIoc_of_le (by linarith [hs.1])] at hv
        simp [hF, not_le.2 hv.1]
    rw [h1, h2, add_zero]
  have hAI : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → IntervalIntegrable (Am X t) volume a b := by
    intro a b ha hab hbt
    have hI : IntervalIntegrable (fun s => ∫ v in (0 : ℝ)..t, F s v) volume a b :=
      ii_of_bdd _ (meas_inner F hFm t) (1 * t) (abs_inner_le F 1 hFa t (by linarith)) a b
    rw [intervalIntegrable_iff] at hI ⊢
    refine hI.congr_fun (fun s hs => ?_) measurableSet_uIoc
    rw [uIoc_of_le hab] at hs
    exact (hAeq s ⟨by linarith [hs.1], by linarith [hs.2]⟩).symm
  set B : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, Am X t s with hB
  have hlin : ∀ r : ℝ, ∫ s in (0 : ℝ)..r, s = r ^ 2 / 2 := by
    intro r; simp [integral_id]
  have hlin' : ∀ r : ℝ, ∫ s in (0 : ℝ)..r, (r - s) = r ^ 2 / 2 := by
    intro r
    have := intervalIntegral.integral_comp_sub_left (fun s : ℝ => s) r (a := 0) (b := r)
    rw [this]; simp [integral_id]
  -- inequality (35)
  have h35 : ∀ r ∈ Icc (0 : ℝ) t, 2 * B r - r ^ 2 ≤ r * Am X t r := by
    intro r hr
    obtain ⟨hr0, hrt⟩ := hr
    set F1 : ℝ → ℝ → ℝ := fun v s => X (v, v + s) with hF1
    set F2 : ℝ → ℝ → ℝ := fun v s => X (v + s, v + r) with hF2
    have hF1m : Measurable (Function.uncurry F1) := hXm.comp (by fun_prop)
    have hF2m : Measurable (Function.uncurry F2) := hXm.comp (by fun_prop)
    have hF1s : Measurable (Function.uncurry (fun s v => F1 v s)) := hXm.comp (by fun_prop)
    have hF2s : Measurable (Function.uncurry (fun s v => F2 v s)) := hXm.comp (by fun_prop)
    have hI1 : ∀ a b, IntervalIntegrable (fun v => ∫ s in (0 : ℝ)..r, F1 v s) volume a b :=
      fun a b => ii_of_bdd _ (meas_inner F1 hF1m r) (1 * r)
        (abs_inner_le F1 1 (fun _ _ => hXa _) r hr0) a b
    have hI2 : ∀ a b, IntervalIntegrable (fun v => ∫ s in (0 : ℝ)..r, F2 v s) volume a b :=
      fun a b => ii_of_bdd _ (meas_inner F2 hF2m r) (1 * r)
        (abs_inner_le F2 1 (fun _ _ => hXa _) r hr0) a b
    have hJ1 : ∀ a b, IntervalIntegrable (fun s => ∫ v in (0 : ℝ)..(t - r), F1 v s) volume a b :=
      fun a b => ii_of_bdd _ (meas_inner _ hF1s (t - r)) (1 * (t - r))
        (abs_inner_le _ 1 (fun _ _ => hXa _) (t - r) (by linarith)) a b
    have hJ2 : ∀ a b, IntervalIntegrable (fun s => ∫ v in (0 : ℝ)..(t - r), F2 v s) volume a b :=
      fun a b => ii_of_bdd _ (meas_inner _ hF2s (t - r)) (1 * (t - r))
        (abs_inner_le _ 1 (fun _ _ => hXa _) (t - r) (by linarith)) a b
    -- integrate Lemma 3.6 over v
    have hstep1 : (∫ v in (0 : ℝ)..(t - r), ∫ s in (0 : ℝ)..r, F1 v s) +
        (∫ v in (0 : ℝ)..(t - r), ∫ s in (0 : ℝ)..r, F2 v s) ≤ r * Am X t r := by
      rw [← intervalIntegral.integral_add (hI1 _ _) (hI2 _ _), Am,
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by linarith) ((hI1 _ _).add (hI2 _ _))
        ((hdiagI r 0 (t - r)).const_mul r)
      intro v hv
      exact h36 v r hv.1 hr0 (by linarith [hv.2])
    rw [swap_box F1 hF1m 1 (fun _ _ => hXa _) (t - r) r (by linarith) hr0,
      swap_box F2 hF2m 1 (fun _ _ => hXa _) (t - r) r (by linarith) hr0] at hstep1
    -- compare inner integrals with A
    have hc1 : ∫ s in (0 : ℝ)..r, (Am X t s - (r - s)) ≤
        ∫ s in (0 : ℝ)..r, ∫ v in (0 : ℝ)..(t - r), F1 v s := by
      apply intervalIntegral.integral_mono_on hr0
        ((hAI 0 r le_rfl hr0 hrt).sub (Continuous.intervalIntegrable (by fun_prop) _ _)) (hJ1 _ _)
      intro s hs
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (hdiagI s 0 (t - r))
        (hdiagI s (t - r) (t - s))
      have hle := intervalIntegral.integral_mono_on (by linarith [hs.2]) (hdiagI s (t - r) (t - s))
        (intervalIntegrable_const (c := (1 : ℝ))) (fun v _ => hX1 (v, v + s))
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
      simp only [Am, hF1]
      linarith
    have hc2 : ∫ s in (0 : ℝ)..r, (Am X t (r - s) - s) ≤
        ∫ s in (0 : ℝ)..r, ∫ v in (0 : ℝ)..(t - r), F2 v s := by
      have hAr : IntervalIntegrable (fun s => Am X t (r - s)) volume 0 r := by
        have := (hAI 0 r le_rfl hr0 hrt).comp_sub_left r
        simpa using this.symm
      apply intervalIntegral.integral_mono_on hr0 (hAr.sub (Continuous.intervalIntegrable (by fun_prop) _ _)) (hJ2 _ _)
      intro s hs
      have hshift : ∫ v in (0 : ℝ)..(t - r), F2 v s =
          ∫ l in s..(t - (r - s)), X (l, l + (r - s)) := by
        have := intervalIntegral.integral_comp_add_right (fun l => X (l, l + (r - s))) s
          (a := 0) (b := t - r)
        simp only [zero_add] at this
        rw [show t - r + s = t - (r - s) by ring] at this
        rw [← this]
        apply intervalIntegral.integral_congr
        intro v _
        simp only [hF2]
        congr 2; ring
      rw [hshift]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (hdiagI (r - s) 0 s)
        (hdiagI (r - s) s (t - (r - s)))
      have hle := intervalIntegral.integral_mono_on hs.1 (hdiagI (r - s) 0 s)
        (intervalIntegrable_const (c := (1 : ℝ))) (fun v _ => hX1 (v, v + (r - s)))
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hle
      simp only [Am]
      linarith
    have hv1 : ∫ s in (0 : ℝ)..r, (Am X t s - (r - s)) = B r - r ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub (hAI 0 r le_rfl hr0 hrt) (Continuous.intervalIntegrable (by fun_prop) _ _), hlin']
    have hv2 : ∫ s in (0 : ℝ)..r, (Am X t (r - s) - s) = B r - r ^ 2 / 2 := by
      have hAr : IntervalIntegrable (fun s => Am X t (r - s)) volume 0 r := by
        have := (hAI 0 r le_rfl hr0 hrt).comp_sub_left r
        simpa using this.symm
      rw [intervalIntegral.integral_sub hAr (Continuous.intervalIntegrable (by fun_prop) _ _), hlin,
        intervalIntegral.integral_comp_sub_left (fun s => Am X t s) r]
      simp [hB]
    linarith
  -- facts about B
  have hBnn : ∀ u ∈ Icc (0 : ℝ) t, 0 ≤ B u := fun u hu =>
    intervalIntegral.integral_nonneg hu.1 (fun s hs => hA0 s (by linarith [hs.2, hu.2]))
  have hBt : B t ≤ t ^ 2 / 2 := by
    have := intervalIntegral.integral_mono_on (by linarith) (hAI 0 t le_rfl (by linarith) le_rfl)
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun s : ℝ => t - s) 0 t)
      (fun s hs => hA1 s hs.2)
    rw [hlin'] at this; exact this
  have hA0t := hAI 0 t le_rfl (by linarith) le_rfl
  have hBac : AbsolutelyContinuousOnInterval B 0 t :=
    hA0t.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hderB := hA0t.ae_hasDerivAt_integral
  -- inequality (37) for r ≥ 1
  have h37 : ∀ r ∈ Icc (1 : ℝ) t, B r ≤ r ^ 2 * (1 / 2 + Real.log t) := by
    intro r hr
    obtain ⟨hr1, hrt⟩ := hr
    have hr0 : 0 < r := by linarith
    have hsub : uIcc r t ⊆ uIcc 0 t := by
      rw [uIcc_of_le hrt, uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl
    have hinv : AbsolutelyContinuousOnInterval (fun u : ℝ => (u ^ 2)⁻¹) r t := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      apply ContDiffOn.inv (by fun_prop)
      intro x hx
      rw [uIcc_of_le hrt] at hx
      have : 0 < x := by linarith [hx.1]
      positivity
    have hG := (hBac.mono hsub).fun_mul hinv
    have hftc := hG.integral_deriv_eq_sub
    have hae : ∀ᵐ u ∂(volume.restrict (Icc r t)), -(u⁻¹) ≤
        deriv (fun u => B u * (u ^ 2)⁻¹) u := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hderB] with u hu hut
      have hu0 : 0 < u := by linarith [hut.1]
      have hmem : u ∈ uIcc 0 t := by
        rw [uIcc_of_le (by linarith)]; exact ⟨hu0.le, hut.2⟩
      have hBd : HasDerivAt B (Am X t u) u := hu hmem 0 left_mem_uIcc
      have hid := ((hasDerivAt_pow 2 u).inv (by positivity))
      have hd : HasDerivAt (fun u => B u * (u ^ 2)⁻¹)
          (Am X t u * (u ^ 2)⁻¹ + B u * (-(↑2 * u ^ (2 - 1)) / (u ^ 2) ^ 2)) u := hBd.mul hid
      rw [hd.deriv]
      have k := h35 u ⟨hu0.le, hut.2⟩
      have e : Am X t u * (u ^ 2)⁻¹ + B u * (-(↑2 * u ^ (2 - 1)) / (u ^ 2) ^ 2) + u⁻¹ =
          (u * Am X t u - (2 * B u - u ^ 2)) / u ^ 3 := by
        field_simp; ring
      have : 0 ≤ (u * Am X t u - (2 * B u - u ^ 2)) / u ^ 3 :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have hmono := intervalIntegral.integral_mono_ae_restrict hrt
      ((intervalIntegral.intervalIntegrable_inv (f := fun x => x) (fun x hx => by
          rw [uIcc_of_le hrt] at hx; linarith [hx.1]) continuousOn_id).neg)
      hG.intervalIntegrable_deriv hae
    simp only [Pi.neg_apply] at hmono
    rw [hftc, intervalIntegral.integral_neg, integral_inv (by
      rw [uIcc_of_le hrt]; intro h; linarith [h.1])] at hmono
    have hGt : B t * (t ^ 2)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
    have hlog : Real.log (t / r) ≤ Real.log t := by
      rw [Real.log_div (by linarith) (by linarith)]
      linarith [Real.log_nonneg hr1]
    have h3 : B r * (r ^ 2)⁻¹ ≤ 1 / 2 + Real.log t := by linarith
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h3
    linarith
  -- integration by parts
  set L := 1 / 2 + Real.log t with hL
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht
  have hf : AbsolutelyContinuousOnInterval (fun u : ℝ => u * Real.exp (-u)) 0 t :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hibp := hf.integral_mul_deriv_eq_deriv_mul hBac
  have hdf : ∀ x : ℝ, deriv (fun u : ℝ => u * Real.exp (-u)) x = (1 - x) * Real.exp (-x) := by
    intro x
    have h : HasDerivAt (fun u : ℝ => u * Real.exp (-u)) ((1 - x) * Real.exp (-x)) x := by
      have h0 : HasDerivAt (fun u : ℝ => u * Real.exp (-u))
          (1 * Real.exp (-x) + x * (Real.exp (-x) * -1)) x :=
        (hasDerivAt_id' x).mul ((hasDerivAt_neg x).exp)
      exact h0.congr_deriv (by ring)
    exact h.deriv
  have hlhs : ∫ r in (0 : ℝ)..t, r * Real.exp (-r) * Am X t r =
      ∫ x in (0 : ℝ)..t, x * Real.exp (-x) * deriv B x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hderB] with u hu hut
    have hmem : u ∈ uIcc 0 t := uIoc_subset_uIcc hut
    have hBd : HasDerivAt B (Am X t u) u := hu hmem 0 left_mem_uIcc
    rw [hBd.deriv]
  have hB0 : B 0 = 0 := by simp [hB]
  simp only [hdf, hB0, mul_zero, sub_zero] at hibp
  rw [hlhs, hibp]
  have hBc : ContinuousOn B (uIcc 0 t) := hBac.continuousOn
  have hBc' : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → ContinuousOn B (uIcc a b) := by
    intro a b ha hab hbt
    apply hBc.mono
    rw [uIcc_of_le hab, uIcc_of_le (by linarith)]; exact Icc_subset_Icc ha hbt
  have hgi : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t →
      IntervalIntegrable (fun x => (x - 1) * Real.exp (-x) * B x) volume a b := by
    intro a b ha hab hbt
    apply ContinuousOn.intervalIntegrable
    exact ((by fun_prop : Continuous fun x : ℝ => (x - 1) * Real.exp (-x)).continuousOn).mul
      (hBc' a b ha hab hbt)
  have hneg : -(∫ x in (0 : ℝ)..t, (1 - x) * Real.exp (-x) * B x) =
      ∫ x in (0 : ℝ)..t, (x - 1) * Real.exp (-x) * B x := by
    rw [← intervalIntegral.integral_neg]
    congr 1; funext x; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hgi 0 1 le_rfl zero_le_one ht)
    (hgi 1 t zero_le_one ht le_rfl)] at hneg
  have hpart1 : ∫ x in (0 : ℝ)..1, (x - 1) * Real.exp (-x) * B x ≤ 0 := by
    have := intervalIntegral.integral_mono_on zero_le_one (hgi 0 1 le_rfl zero_le_one ht)
      (intervalIntegrable_const (c := (0 : ℝ))) (fun x hx => by
        have hb := hBnn x ⟨hx.1, by linarith [hx.2]⟩
        have he := Real.exp_pos (-x)
        have : (x - 1) * Real.exp (-x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2])
          he.le
        exact mul_nonpos_of_nonpos_of_nonneg this hb)
    simpa using this
  set Fp : ℝ → ℝ := fun x => -(x ^ 3 + 2 * x ^ 2 + 4 * x + 4) * Real.exp (-x) with hFp
  have hFpd : ∀ x, HasDerivAt Fp ((x ^ 3 - x ^ 2) * Real.exp (-x)) x := by
    intro x
    have h0 : HasDerivAt Fp
        (-(((3 : ℕ) : ℝ) * x ^ (3 - 1) + 2 * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) + 4 * 1) * Real.exp (-x) +
          (-(x ^ 3 + 2 * x ^ 2 + 4 * x + 4)) * (Real.exp (-x) * -1)) x :=
      (((((hasDerivAt_pow 3 x).add ((hasDerivAt_pow 2 x).const_mul 2)).add
        ((hasDerivAt_id' x).const_mul 4)).add_const 4).neg).mul ((hasDerivAt_neg x).exp)
    refine h0.congr_deriv ?_
    push_cast
    ring
  have hpart2 : ∫ x in (1 : ℝ)..t, (x - 1) * Real.exp (-x) * B x ≤ L * (Fp t - Fp 1) := by
    have hint2 : IntervalIntegrable (fun x => L * ((x ^ 3 - x ^ 2) * Real.exp (-x))) volume 1 t :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h1 := intervalIntegral.integral_mono_on ht (hgi 1 t zero_le_one ht le_rfl) hint2
      (fun x hx => by
        have hb := h37 x hx
        have he := Real.exp_pos (-x)
        have hx1 : 0 ≤ (x - 1) * Real.exp (-x) := mul_nonneg (by linarith [hx.1]) he.le
        calc (x - 1) * Real.exp (-x) * B x ≤ (x - 1) * Real.exp (-x) * (x ^ 2 * L) :=
              mul_le_mul_of_nonneg_left hb hx1
          _ = L * ((x ^ 3 - x ^ 2) * Real.exp (-x)) := by ring)
    have h2 : ∫ x in (1 : ℝ)..t, L * ((x ^ 3 - x ^ 2) * Real.exp (-x)) = L * (Fp t - Fp 1) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Fp)]
      · intro x _
        exact hFpd x
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    linarith
  -- final arithmetic
  have hF1 : Fp 1 = -11 * Real.exp (-1) := by simp [hFp]; ring
  have het : 0 < Real.exp (-t) := Real.exp_pos _
  have hFt : Fp t ≤ -(t ^ 3 * Real.exp (-t)) := by
    simp only [hFp]
    have : 0 ≤ (2 * t ^ 2 + 4 * t + 4) * Real.exp (-t) := by positivity
    nlinarith
  have hBtL : B t ≤ t ^ 2 * L := by
    have : t ^ 2 / 2 ≤ t ^ 2 * L := by rw [hL]; nlinarith [sq_nonneg t]
    linarith
  have hfirst : t * Real.exp (-t) * B t ≤ L * (t ^ 3 * Real.exp (-t)) := by
    have := mul_le_mul_of_nonneg_left hBtL (by positivity : 0 ≤ t * Real.exp (-t))
    nlinarith
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hfin : L * (Fp t - Fp 1) + t * Real.exp (-t) * B t ≤ 11 / Real.exp 1 * L := by
    rw [hF1, Real.exp_neg 1]
    have := mul_le_mul_of_nonneg_left hFt hL0
    have e : 11 / Real.exp 1 * L = L * (11 * (Real.exp 1)⁻¹) := by ring
    nlinarith
  linarith

end Sol_MBT_5_4

open MoneyBurningTrade.IndependentSurplus MoneyBurningTrade.IndependentSurplus.Supplement in
theorem solution (t : ℝ) (ht : 4 ≤ t) (M : SecondBestBT.Mechanism)
    (hM : IsMechanism (Set.Icc 0 t) M) (hdsic : IsDSIC (Set.Icc 0 t) M)
    (hir : IsIR (Set.Icc 0 t) M) (hwbb : IsWBB (Set.Icc 0 t) M) :
    ∫ r in (0 : ℝ)..t, r * Real.exp (-r) * tradeMass M t r ≤
      1 + 11 / Real.exp 1 * (1 / 2 + Real.log t) := by
  have h0t : (0 : ℝ) ≤ t := by linarith
  set X : ℝ × ℝ → ℝ := fun p => M.x ((Set.projIcc 0 t h0t p.1 : ℝ), (Set.projIcc 0 t h0t p.2 : ℝ))
    with hXdef
  have hXm : Measurable X := by
    have hc : Measurable (fun p : ℝ × ℝ => (Set.projIcc 0 t h0t p.1, Set.projIcc 0 t h0t p.2)) :=
      ((continuous_projIcc.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd)).measurable
    exact hM.1.comp hc
  have hXeq : ∀ a b, a ∈ Set.Icc 0 t → b ∈ Set.Icc 0 t → X (a, b) = M.x (a, b) := by
    intro a b ha hb
    simp [hXdef, Set.projIcc_of_mem h0t ha, Set.projIcc_of_mem h0t hb]
  have hX01 : ∀ p, 0 ≤ X p ∧ X p ≤ 1 := fun p =>
    hM.2.2.2 _ (Set.projIcc 0 t h0t p.1).2 _ (Set.projIcc 0 t h0t p.2).2
  have key := Sol_MBT_5_4.analytic t (by linarith) X hXm (fun p => (hX01 p).1)
    (fun p => (hX01 p).2)
    (fun v r hv hr hvr => Sol_MBT_5_4.lemma36 t M X hXeq hdsic hir hwbb v r hv hr hvr)
  have hcongr : ∫ r in (0 : ℝ)..t, r * Real.exp (-r) * tradeMass M t r =
      ∫ r in (0 : ℝ)..t, r * Real.exp (-r) * Sol_MBT_5_4.Am X t r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le h0t] at hr
    simp only [tradeMass, Sol_MBT_5_4.Am]
    congr 1
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by linarith [hr.2])] at hv
    simp only
    rw [hXeq v (v + r) ⟨hv.1, by linarith [hv.2, hr.1]⟩ ⟨by linarith [hv.1, hr.1], by linarith [hv.2]⟩]
  rw [hcongr]
  exact key
