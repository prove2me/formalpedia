-- Prove2me | solution 1 for NatInvMeasMWU.claim_5_3_2_full_density
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:13:17.790345+00:00
-- url     : https://prove2.me/submissions/2a9eca92-7bd3-41eb-b177-b014858eb516

import Theorems.hex_d5.hex_be.Thm_NatInvMeasMWU_claim_5_3_2_core_facts
import Theorems.hex_26.hex_74.Thm_NatInvMeasMWU_claim_5_3_2_unif_abs_cont_y
import Theorems.hex_22.hex_ac.Thm_NatInvMeasMWU_claim_5_3_2_no_homtervals
import Theorems.hex_39.hex_b6.Thm_NatInvMeasMWU_claim_5_3_2_koebe_lap

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace FDAux
open NatInvMeasMWU

theorem F_diff (a b : ℝ) : Differentiable ℝ (Fconj a b) := by
  intro y
  unfold Fconj
  have : (Real.exp (-a * y) + 1) ≠ 0 := by positivity
  fun_prop (disch := positivity)

theorem iter_inv (f : ℝ → ℝ) (B : Set ℝ) (h : f ⁻¹' B = B) : ∀ n : ℕ, f^[n] ⁻¹' B = B
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ, Set.preimage_comp, iter_inv f B h n, h]

theorem inj_mono (f : ℝ → ℝ) (S : Set ℝ) (m n : ℕ) (hmn : m ≤ n) (h : InjOn f^[n] S) :
    InjOn f^[m] S := by
  intro x hx y hy hxy
  apply h hx hy
  obtain ⟨k, rfl⟩ : ∃ k, n = k + m := ⟨n - m, by omega⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hxy]

/-- change of variables with distortion -/
theorem vol_img (g : ℝ → ℝ) (hg : Differentiable ℝ g) (E : Set ℝ) (hE : MeasurableSet E)
    (hinj : InjOn g E) :
    volume (g '' E) = ∫⁻ x in E, ENNReal.ofReal (|deriv g x|) := by
  have := lintegral_image_eq_lintegral_abs_deriv_mul hE
    (fun x _ => (hg x).hasDerivAt.hasDerivWithinAt) hinj (fun _ => (1 : ℝ≥0∞))
  simpa using this

theorem meas_d (g : ℝ → ℝ) : Measurable fun x => ENNReal.ofReal (|deriv g x|) :=
  ENNReal.measurable_ofReal.comp (measurable_deriv g).abs


theorem distort (g : ℝ → ℝ) (hg : Differentiable ℝ g) (A : Set ℝ) (hA : MeasurableSet A)
    (hinv : g ⁻¹' A = A) (s t c δ : ℝ) (hst : s < t) (hδ : 0 < δ) (hinj : InjOn g (Icc s t))
    (himg : g '' Icc s t = Icc (c - δ) (c + δ))
    (hdist : ∀ y ∈ Icc s t, ∀ w ∈ Icc s t, |deriv g y| ≤ 9 * |deriv g w|) :
    volume (Icc (c - δ) (c + δ) \ A) ≤
      81 * ENNReal.ofReal (2 * δ) * (1 - volume (A ∩ Icc s t) / volume (Icc s t)) := by
  set W := Icc s t with hWdef
  have hsW : s ∈ W := ⟨le_rfl, hst.le⟩
  set c0 := |deriv g s|
  have hlow : ∀ y ∈ W, c0 / 9 ≤ |deriv g y| := by
    intro y hy; have := hdist s hsW y hy; linarith
  have hup : ∀ y ∈ W, |deriv g y| ≤ 9 * c0 := fun y hy => hdist y hy s hsW
  have hWm : MeasurableSet W := measurableSet_Icc
  have hW0 : volume W ≠ 0 := by rw [hWdef, Real.volume_Icc]; simp [hst]
  have hWt : volume W ≠ ⊤ := by rw [hWdef, Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  -- (a)
  have ha : ENNReal.ofReal (c0 / 9) * volume W ≤ ENNReal.ofReal (2 * δ) := by
    have e : volume (g '' W) = ENNReal.ofReal (2 * δ) := by
      rw [himg, Real.volume_Icc]; congr 1; ring
    rw [← e, vol_img g hg W hWm hinj, ← setLIntegral_const]
    exact setLIntegral_mono (meas_d g) fun y hy => ENNReal.ofReal_le_ofReal (hlow y hy)
  -- (b)
  have hsub : Icc (c - δ) (c + δ) \ A ⊆ g '' (W \ A) := by
    rintro y ⟨hy, hyA⟩
    rw [← himg] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    refine ⟨w, ⟨hw, fun hwA => hyA ?_⟩, rfl⟩
    have : w ∈ g ⁻¹' A := by rw [hinv]; exact hwA
    exact this
  have hb : volume (g '' (W \ A)) ≤ ENNReal.ofReal (9 * c0) * volume (W \ A) := by
    rw [vol_img g hg (W \ A) (hWm.diff hA) (hinj.mono sdiff_subset), ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun y hy => ENNReal.ofReal_le_ofReal (hup y hy.1)
  -- (c)
  have hdiff : volume (W \ A) / volume W = 1 - volume (A ∩ W) / volume W := by
    have h1 : volume (W ∩ A) + volume (W \ A) = volume W := measure_inter_add_sdiff W hA
    have h2 : volume (W \ A) = volume W - volume (W ∩ A) :=
      ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top hWt (measure_mono inter_subset_left))
        (by rw [add_comm]; exact h1)
    rw [h2, ENNReal.sub_div (fun _ _ => hW0), ENNReal.div_self hW0 hWt, inter_comm]
  have h81 : ENNReal.ofReal (9 * c0) = 81 * ENNReal.ofReal (c0 / 9) := by
    rw [show 9 * c0 = 81 * (c0 / 9) by ring, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc volume (Icc (c - δ) (c + δ) \ A) ≤ volume (g '' (W \ A)) := measure_mono hsub
    _ ≤ ENNReal.ofReal (9 * c0) * volume (W \ A) := hb
    _ = 81 * (ENNReal.ofReal (c0 / 9) * volume W) * (volume (W \ A) / volume W) := by
        have e := ENNReal.div_mul_cancel (b := volume (W \ A)) hW0 hWt
        rw [h81]
        calc 81 * ENNReal.ofReal (c0 / 9) * volume (W \ A)
            = 81 * ENNReal.ofReal (c0 / 9) * (volume (W \ A) / volume W * volume W) := by rw [e]
          _ = _ := by ring
    _ ≤ 81 * ENNReal.ofReal (2 * δ) * (volume (W \ A) / volume W) := by gcongr
    _ = 81 * ENNReal.ofReal (2 * δ) * (1 - volume (A ∩ W) / volume W) := by rw [hdiff]

end FDAux

open FDAux NatInvMeasMWU in
theorem solution (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∀ A : Set ℝ, MeasurableSet A → Fconj a b ⁻¹' A = A →
      volume (Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩ A) ≠ 0 →
      ∃ u v : ℝ, Fconj a b (yr a) ≤ u ∧ u < v ∧ v ≤ Fconj a b (yl a) ∧
        volume (Icc u v \ A) = 0 := by
  intro A hA hinv hpos
  obtain ⟨-, -, h01, h1l, hlf, hf0, hr5, -, -, -, -, hK⟩ :=
    claim_5_3_2_core_facts a b ha₁ ha₂ hb₁ hb₂ h₂
  have UAC := claim_5_3_2_unif_abs_cont_y a b ha₁ ha₂ hb₁ hb₂ h₂ h₃
  have hNH := claim_5_3_2_no_homtervals a b ha₁ ha₂ hb₁ hb₂ h₂ h₃
  have hKL := claim_5_3_2_koebe_lap a b ha₁ ha₂ hb₁ hb₂ h₂ h₃
  set F := Fconj a b with hFdef
  set p0 := F (yr a) with hp0
  set p5 := F (yl a) with hp5
  set p1 := F p5 with hp1
  set K := Icc p0 p5 with hKdef
  obtain ⟨far, hfar⟩ : ∃ far : ℕ → ℝ → ℝ → Prop, ∀ n x δ, far n x δ ↔
      (3 * δ ≤ |F^[n] x - p0| ∧ 3 * δ ≤ |F^[n] x - yl a| ∧ 3 * δ ≤ |F^[n] x - p5| ∧
        3 * δ ≤ |F^[n] x - p1| ∧ 3 * δ ≤ |F^[n] x - yf a b|) := ⟨_, fun _ _ _ => Iff.rfl⟩
  -- (A) almost every orbit returns infinitely often far from P
  have hGR : ∀ᵐ x, x ∈ K → ∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N, far n x δ := by
    set bad := {x | x ∈ K ∧ ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ¬ far n x δ} with hbad
    have hbad0 : volume bad = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
      rw [zero_add]
      obtain ⟨η, hη, hηS⟩ := UAC ε (by exact_mod_cast hε)
      obtain ⟨r0, -, hr0pos, hr0⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
      have hr0p : 0 < r0 := ENNReal.ofReal_pos.1 hr0pos
      set r := r0 / 10 with hr
      have hrp : 0 < r := by positivity
      set Sr := ball p0 r ∪ ball (yl a) r ∪ ball p5 r ∪ ball p1 r ∪ ball (yf a b) r with hSr
      have hSm : MeasurableSet Sr :=
        (((measurableSet_ball.union measurableSet_ball).union measurableSet_ball).union
          measurableSet_ball).union measurableSet_ball
      have hSv : volume Sr < η := by
        have u := fun (X Y : Set ℝ) => measure_union_le (μ := volume) X Y
        calc volume Sr
            ≤ volume (ball p0 r ∪ ball (yl a) r ∪ ball p5 r ∪ ball p1 r) +
                volume (ball (yf a b) r) := u _ _
          _ ≤ volume (ball p0 r ∪ ball (yl a) r ∪ ball p5 r) + volume (ball p1 r) +
                volume (ball (yf a b) r) := by gcongr; exact u _ _
          _ ≤ volume (ball p0 r ∪ ball (yl a) r) + volume (ball p5 r) + volume (ball p1 r) +
                volume (ball (yf a b) r) := by gcongr; exact u _ _
          _ ≤ volume (ball p0 r) + volume (ball (yl a) r) + volume (ball p5 r) +
                volume (ball p1 r) + volume (ball (yf a b) r) := by gcongr; exact u _ _
          _ = ENNReal.ofReal r0 := by
                simp only [Real.volume_ball]
                rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1
                rw [hr]; ring
          _ < η := hr0
      set E : ℕ → Set ℝ := fun N => K ∩ ⋂ n ∈ Ici N, F^[n] ⁻¹' Sr with hE
      have hEm : Monotone E := fun N M hNM x hx =>
        ⟨hx.1, mem_iInter₂.2 fun n hn => mem_iInter₂.1 hx.2 n (le_trans hNM hn)⟩
      have hEv : ∀ N, volume (E N) ≤ ε := fun N =>
        (measure_mono (fun x hx => ⟨hx.1, mem_iInter₂.1 hx.2 N (le_refl N)⟩ :
          E N ⊆ K ∩ F^[N] ⁻¹' Sr)).trans (hηS Sr hSm hSv N)
      have hsub : bad ⊆ ⋃ N, E N := by
        rintro x ⟨hxK, hx⟩
        obtain ⟨N, hN⟩ := hx (r / 3) (by positivity)
        refine mem_iUnion.2 ⟨N, hxK, mem_iInter₂.2 fun n hn => ?_⟩
        have hnf := hN n hn
        rw [hfar] at hnf
        simp only [not_and_or, not_le] at hnf
        have e3 : 3 * (r / 3) = r := by ring
        rw [e3] at hnf
        show F^[n] x ∈ Sr
        rcases hnf with h | h | h | h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (by rw [mem_ball, Real.dist_eq]; exact h))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (by rw [mem_ball, Real.dist_eq]; exact h))))
        · exact Or.inl (Or.inl (Or.inr (by rw [mem_ball, Real.dist_eq]; exact h)))
        · exact Or.inl (Or.inr (by rw [mem_ball, Real.dist_eq]; exact h))
        · exact Or.inr (by rw [mem_ball, Real.dist_eq]; exact h)
      calc volume bad ≤ volume (⋃ N, E N) := measure_mono hsub
        _ = ⨆ N, volume (E N) := hEm.measure_iUnion
        _ ≤ ε := iSup_le hEv
    have := measure_eq_zero_iff_ae_notMem.1 hbad0
    filter_upwards [this] with x hx hxK
    by_contra hcon
    push Not at hcon
    exact hx ⟨hxK, hcon⟩
  -- (B) density points
  obtain ⟨Dp, hDp⟩ : ∃ Dp : ℝ → Prop, ∀ x, Dp x ↔ (∀ (w r : ℕ → ℝ),
      Tendsto r atTop (𝓝[>] 0) → (∀ᶠ k in atTop, x ∈ closedBall (w k) (1 * r k)) →
      Tendsto (fun k => volume (A ∩ closedBall (w k) (r k)) / volume (closedBall (w k) (r k)))
        atTop (𝓝 1)) := ⟨_, fun _ => Iff.rfl⟩
  have hD := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure ℝ) A 1
  have hD' : ∀ᵐ x, x ∈ A → Dp x := by
    filter_upwards [(ae_restrict_iff' hA).1 hD] with x hx hxA
    exact (hDp x).2 fun w r hr hmem => hx hxA w r hr hmem
  have hnull : volume ({p0, p5} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  have hae2 : ∀ᵐ x, x ∉ ({p0, p5} : Set ℝ) := measure_eq_zero_iff_ae_notMem.1 hnull
  obtain ⟨x, hxK, hxA, hgood, hden, hx05⟩ : ∃ x, x ∈ K ∧ x ∈ A ∧
      (∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N, far n x δ) ∧ Dp x ∧ x ∉ ({p0, p5} : Set ℝ) := by
    by_contra hno
    apply hpos
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hGR, hD', hae2] with x h1 h2 h3
    rintro ⟨hxK, hxA⟩
    exact hno ⟨x, hxK, hxA, h1 hxK, h2 hxA, h3⟩
  have hx0 : p0 < x := lt_of_le_of_ne hxK.1 (fun h => hx05 (Or.inl h.symm))
  have hx5 : x < p5 := lt_of_le_of_ne hxK.2 (fun h => hx05 (Or.inr h))
  -- (D) laps around `x` shrink (no homtervals)
  have hshrink : ∀ ε > 0, ∃ N0 : ℕ, ∀ n ≥ N0, ∀ s t : ℝ, s ≤ x → x ≤ t →
      InjOn F^[n] (Icc s t) → x - ε < s ∧ t < x + ε := by
    intro ε hε
    obtain ⟨n1, hn1⟩ := hNH x (min (x + ε) p5) hxK.1 (lt_min (by linarith) hx5) (min_le_right _ _)
    obtain ⟨n2, hn2⟩ := hNH (max (x - ε) p0) x (le_max_right _ _) (max_lt (by linarith) hx0)
      hxK.2
    refine ⟨max n1 n2, fun n hn s t hs ht hinj => ⟨?_, ?_⟩⟩
    · by_contra hc
      push Not at hc
      exact hn2 (inj_mono F _ n2 n (le_of_max_le_right hn)
        (hinj.mono (Icc_subset_Icc (hc.trans (le_max_left _ _)) ht)))
    · by_contra hc
      push Not at hc
      exact hn1 (inj_mono F _ n1 n (le_of_max_le_left hn)
        (hinj.mono (Icc_subset_Icc hs ((min_le_left _ _).trans hc))))
  -- (E) a sequence of good return times with shrinking laps
  obtain ⟨δ, hδ, hret⟩ := hgood
  have hseq : ∀ k : ℕ, ∃ n : ℕ, ∃ s t : ℝ, far n x δ ∧ s ≤ x ∧ x ≤ t ∧
      InjOn F^[n] (Icc s t) ∧ F^[n] '' Icc s t = Icc (F^[n] x - δ) (F^[n] x + δ) ∧
      (∀ y ∈ Icc s t, ∀ w ∈ Icc s t, |deriv F^[n] y| ≤ 9 * |deriv F^[n] w|) ∧
      x - 1 / ((k : ℝ) + 1) < s ∧ t < x + 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨N0, hN0⟩ := hshrink (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨n, hn, hfn⟩ := hret N0
    obtain ⟨s, t, -, hs, ht, -, hinj, himg, hdist⟩ := hKL δ n x hδ hxK ((hfar n x δ).1 hfn)
    exact ⟨n, s, t, hfn, hs, ht, hinj, himg, hdist, hN0 n hn s t hs ht hinj⟩
  choose n s t hfn hs ht hinj himg hdist hsk htk using hseq
  have hst : ∀ k, s k < t k := by
    intro k
    by_contra hc
    push Not at hc
    have h1 : F^[n k] x - δ ∈ F^[n k] '' Icc (s k) (t k) := by
      rw [himg k]; exact ⟨le_rfl, by linarith⟩
    have h2 : F^[n k] x + δ ∈ F^[n k] '' Icc (s k) (t k) := by
      rw [himg k]; exact ⟨by linarith, le_rfl⟩
    obtain ⟨y1, hy1, e1⟩ := h1
    obtain ⟨y2, hy2, e2⟩ := h2
    have : y1 = y2 := by linarith [hy1.1, hy1.2, hy2.1, hy2.2]
    rw [this] at e1
    linarith
  -- (F) density of `A` on the laps
  set w : ℕ → ℝ := fun k => (s k + t k) / 2 with hw
  set r : ℕ → ℝ := fun k => (t k - s k) / 2 with hr
  have hball : ∀ k, closedBall (w k) (r k) = Icc (s k) (t k) := by
    intro k
    rw [Real.closedBall_eq_Icc]
    congr 1 <;> simp only [hw, hr] <;> ring
  have hr0 : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k =>
      (show 0 < r k by simp only [hr]; linarith [hst k])⟩
    have hup : ∀ k, r k ≤ 1 / ((k : ℝ) + 1) := fun k => by
      simp only [hr]; linarith [hsk k, htk k]
    exact squeeze_zero (fun k => (by simp only [hr]; linarith [hst k] : (0 : ℝ) ≤ r k)) hup
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hmem : ∀ᶠ k in atTop, x ∈ closedBall (w k) (1 * r k) :=
    Eventually.of_forall fun k => by rw [one_mul, hball]; exact ⟨hs k, ht k⟩
  have hratio := (hDp x).1 hden w r hr0 hmem
  simp only [hball] at hratio
  -- (G) bounded distortion transports the density
  have hbound : ∀ k, volume (Icc (F^[n k] x - δ) (F^[n k] x + δ) \ A) ≤
      81 * ENNReal.ofReal (2 * δ) *
        (1 - volume (A ∩ Icc (s k) (t k)) / volume (Icc (s k) (t k))) := fun k =>
    distort (F^[n k]) ((F_diff a b).iterate _) A hA (iter_inv F A hinv _) (s k) (t k) _ δ
      (hst k) hδ (hinj k) (himg k) (hdist k)
  have hlim : Tendsto (fun k => volume (Icc (F^[n k] x - δ) (F^[n k] x + δ) \ A)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun k => 1 - volume (A ∩ Icc (s k) (t k)) / volume (Icc (s k) (t k)))
        atTop (𝓝 0) := by
      have := ENNReal.Tendsto.sub tendsto_const_nhds hratio (Or.inl ENNReal.one_ne_top)
      simpa using this
    have h2 := ENNReal.Tendsto.const_mul h1
      (Or.inr (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top :
        (81 : ℝ≥0∞) * ENNReal.ofReal (2 * δ) ≠ ⊤))
    rw [mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun k => zero_le) hbound
  -- (H) a limit point of the return points
  have hyK : ∀ k, F^[n k] x ∈ K := fun k => hK.iterate _ hxK
  obtain ⟨z, hzK, φ, hφ, hzlim⟩ := isCompact_Icc.tendsto_subseq hyK
  have hz0 : 3 * δ ≤ z - p0 := by
    have hc : Tendsto (fun k => |F^[n (φ k)] x - p0|) atTop (𝓝 |z - p0|) :=
      (hzlim.sub_const p0).abs
    have := ge_of_tendsto hc (Eventually.of_forall fun k => ((hfar _ x δ).1 (hfn (φ k))).1)
    rwa [abs_of_nonneg (by linarith [hzK.1])] at this
  have hz5 : 3 * δ ≤ p5 - z := by
    have hc : Tendsto (fun k => |F^[n (φ k)] x - p5|) atTop (𝓝 |z - p5|) :=
      (hzlim.sub_const p5).abs
    have := ge_of_tendsto hc (Eventually.of_forall fun k =>
      ((hfar _ x δ).1 (hfn (φ k))).2.2.1)
    rwa [abs_of_nonpos (by linarith [hzK.2]), neg_sub] at this
  refine ⟨z - δ / 2, z + δ / 2, by linarith, by linarith, by linarith, ?_⟩
  have hev : ∀ᶠ k in atTop, |F^[n (φ k)] x - z| < δ / 2 :=
    ((Metric.tendsto_nhds.1 hzlim) (δ / 2) (by linarith)).mono fun k hk => by
      rwa [Real.dist_eq] at hk
  have hlimφ := hlim.comp hφ.tendsto_atTop
  refine le_antisymm (ge_of_tendsto hlimφ ?_) bot_le
  filter_upwards [hev] with k hk
  simp only [Function.comp_apply]
  apply measure_mono
  apply sdiff_subset_sdiff_left
  have := abs_lt.1 hk
  exact Icc_subset_Icc (by linarith [this.2]) (by linarith [this.1])
