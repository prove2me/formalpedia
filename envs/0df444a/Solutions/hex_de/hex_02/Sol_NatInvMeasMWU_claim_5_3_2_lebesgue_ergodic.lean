-- Prove2me | solution 1 for NatInvMeasMWU.claim_5_3_2_lebesgue_ergodic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:51:32.11877+00:00
-- url     : https://prove2.me/submissions/c7142c62-835e-47b8-b0c4-065ff05e6bdc

import Theorems.hex_d5.hex_be.Thm_NatInvMeasMWU_claim_5_3_2_core_facts
import Theorems.hex_07.hex_07.Thm_NatInvMeasMWU_claim_5_3_2_core_ergodic

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace ErgTAux
open NatInvMeasMWU

noncomputable def σ (a y : ℝ) : ℝ := 1 / (Real.exp (-a * y) + 1)

theorem σ_pos (a y : ℝ) : 0 < σ a y := by unfold σ; positivity

theorem σ_lt_one (a y : ℝ) : σ a y < 1 := by
  unfold σ
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-a * y)]

theorem σ_strictMono {a : ℝ} (ha : 0 < a) : StrictMono (σ a) := by
  intro y y' h
  unfold σ
  apply one_div_lt_one_div_of_lt (by positivity)
  have : Real.exp (-a * y') < Real.exp (-a * y) := Real.exp_lt_exp.2 (by nlinarith)
  linarith

theorem hasDerivAt_σ (a y : ℝ) : HasDerivAt (σ a) (a * σ a y * (1 - σ a y)) y := by
  have hE : HasDerivAt (fun y => Real.exp (-a * y) + 1) (Real.exp (-a * y) * (-a)) y := by
    have := ((hasDerivAt_id y).const_mul (-a)).exp
    simpa using this.add_const 1
  have hne : Real.exp (-a * y) + 1 ≠ 0 := by positivity
  have h := hE.inv hne
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_deriv ?_
  · simp [σ]
  · simp only [σ]
    field_simp
    ring

theorem σ_cont (a : ℝ) : Continuous (σ a) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_σ a y).continuousAt

theorem F_eq (a b y : ℝ) : Fconj a b y = y + b - σ a y := rfl

theorem hasDerivAt_F (a b y : ℝ) :
    HasDerivAt (Fconj a b) (1 - a * σ a y * (1 - σ a y)) y := by
  have h := (((hasDerivAt_id y).add_const b).sub (hasDerivAt_σ a y))
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => rfl) |>.congr_deriv
    (by simp)

theorem F_cont (a b : ℝ) : Continuous (Fconj a b) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_F a b y).continuousAt

theorem conj (a b y : ℝ) : fMW a b (σ a y) = σ a (Fconj a b y) := by
  unfold fMW
  set E := Real.exp (-a * y) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hx : σ a y = 1 / (E + 1) := rfl
  have key : Real.exp (-a * Fconj a b y) = E * Real.exp (a * (σ a y - b)) := by
    rw [hE, ← Real.exp_add]
    congr 1
    simp only [Fconj, σ]
    ring
  rw [show σ a (Fconj a b y) = 1 / (Real.exp (-a * Fconj a b y) + 1) from rfl, key, hx]
  set G := Real.exp (a * (1 / (E + 1) - b))
  have hG : 0 < G := Real.exp_pos _
  have h1 : (1 + E * G) ≠ 0 := by positivity
  field_simp
  rw [show (1 + (E + 1 - 1) * G) = E * G + 1 by ring, div_self (by positivity)]

theorem vol_image (a : ℝ) (ha : 0 < a) (A : Set ℝ) (hA : MeasurableSet A) :
    volume (σ a '' A) = ∫⁻ x in A, ENNReal.ofReal (|a * σ a x * (1 - σ a x)|) := by
  have := lintegral_image_eq_lintegral_abs_deriv_mul hA
    (fun x _ => (hasDerivAt_σ a x).hasDerivWithinAt) (σ_strictMono ha).injective.injOn
    (fun _ => (1 : ℝ≥0∞))
  simpa using this

theorem σ_surj (a : ℝ) (ha : 0 < a) (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    σ a (-(1 / a) * Real.log (1 / x - 1)) = x := by
  have hp : 0 < 1 / x - 1 := by rw [sub_pos, lt_div_iff₀ h0]; linarith
  unfold σ
  rw [show -a * (-(1 / a) * Real.log (1 / x - 1)) = Real.log (1 / x - 1) by field_simp,
    Real.exp_log hp]
  field_simp
  ring

/-- the zero set of `F'` is null -/
theorem crit_null (a : ℝ) (ha : 4 ≤ a) :
    volume {y : ℝ | 1 - a * σ a y * (1 - σ a y) = 0} = 0 := by
  have ha0 : 0 < a := by linarith
  set r := √(1 / 4 - 1 / a)
  have hr : r ^ 2 = 1 / 4 - 1 / a := Real.sq_sqrt (by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le (by norm_num) ha)
  have hsub : {y : ℝ | 1 - a * σ a y * (1 - σ a y) = 0} ⊆
      σ a ⁻¹' {1 / 2 + r} ∪ σ a ⁻¹' {1 / 2 - r} := by
    intro y hy
    change 1 - a * σ a y * (1 - σ a y) = 0 at hy
    have h2 : (σ a y - 1 / 2) ^ 2 = r ^ 2 := by
      rw [hr]; field_simp; linarith
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h2 with h | h
    · left; simp only [mem_preimage, mem_singleton_iff]; linarith
    · right; simp only [mem_preimage, mem_singleton_iff]; linarith
  have hs : ∀ v : ℝ, volume (σ a ⁻¹' {v}) = 0 := fun v =>
    Set.Subsingleton.measure_zero (fun y hy z hz => (σ_strictMono ha0).injective
      (hy.trans hz.symm)) _
  exact measure_mono_null hsub (measure_union_null (hs _) (hs _))


theorem null_piece (a b : ℝ) (ha : 4 ≤ a) (N E : Set ℝ) (hN : volume N = 0)
    (hE : MeasurableSet E) (hinj : InjOn (Fconj a b) E) (himg : Fconj a b '' E ⊆ N) :
    volume E = 0 := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul hE
    (fun x _ => (hasDerivAt_F a b x).hasDerivWithinAt) hinj (fun _ => (1 : ℝ≥0∞))
  simp only [mul_one, lintegral_const, Measure.restrict_apply, MeasurableSet.univ, univ_inter,
    one_mul] at h
  have hmeas : Measurable fun x => ENNReal.ofReal (|1 - a * σ a x * (1 - σ a x)|) :=
    (ENNReal.continuous_ofReal.comp (by have := σ_cont a; fun_prop)).measurable
  have h0 : ∫⁻ x in E, ENNReal.ofReal (|1 - a * σ a x * (1 - σ a x)|) = 0 := by
    rw [← h]; exact measure_mono_null himg hN
  rw [setLIntegral_eq_zero_iff hE hmeas] at h0
  have hsub : E ⊆ {x | ¬(x ∈ E → ENNReal.ofReal (|1 - a * σ a x * (1 - σ a x)|) = 0)} ∪
      {y : ℝ | 1 - a * σ a y * (1 - σ a y) = 0} := by
    intro x hx
    by_cases hc : ENNReal.ofReal (|1 - a * σ a x * (1 - σ a x)|) = 0
    · right
      rw [ENNReal.ofReal_eq_zero, abs_nonpos_iff] at hc
      exact hc
    · left
      intro h'
      exact hc (h' hx)
  exact measure_mono_null hsub (measure_union_null (ae_iff.1 h0) (crit_null a ha))

theorem preimage_null (a b : ℝ) (ha : 4 ≤ a)
    (hm1 : StrictMonoOn (Fconj a b) (Iic (yl a)))
    (hm2 : StrictAntiOn (Fconj a b) (Icc (yl a) (yr a)))
    (hm3 : StrictMonoOn (Fconj a b) (Ici (yr a))) (N : Set ℝ) (hN : volume N = 0) :
    volume (Fconj a b ⁻¹' N) = 0 := by
  set N' := toMeasurable volume N
  have hN' : volume N' = 0 := by rw [measure_toMeasurable]; exact hN
  have hM : MeasurableSet (Fconj a b ⁻¹' N') :=
    (F_cont a b).measurable (measurableSet_toMeasurable _ _)
  have himg : ∀ T : Set ℝ, Fconj a b '' (Fconj a b ⁻¹' N' ∩ T) ⊆ N' := by
    rintro T _ ⟨x, hx, rfl⟩; exact hx.1
  have hcov : Fconj a b ⁻¹' N ⊆ (Fconj a b ⁻¹' N' ∩ Iic (yl a)) ∪
      (Fconj a b ⁻¹' N' ∩ Icc (yl a) (yr a)) ∪ (Fconj a b ⁻¹' N' ∩ Ici (yr a)) := by
    intro x hx
    have hx' : x ∈ Fconj a b ⁻¹' N' := subset_toMeasurable volume N hx
    rcases le_or_gt x (yl a) with h1 | h1
    · left; left; exact ⟨hx', h1⟩
    rcases le_or_gt x (yr a) with h2 | h2
    · left; right; exact ⟨hx', h1.le, h2⟩
    · right; exact ⟨hx', h2.le⟩
  refine measure_mono_null hcov (measure_union_null (measure_union_null ?_ ?_) ?_)
  · exact null_piece a b ha N' _ hN' (hM.inter measurableSet_Iic)
      (hm1.injOn.mono inter_subset_right) (himg _)
  · exact null_piece a b ha N' _ hN' (hM.inter measurableSet_Icc)
      (hm2.injOn.mono inter_subset_right) (himg _)
  · exact null_piece a b ha N' _ hN' (hM.inter measurableSet_Ici)
      (hm3.injOn.mono inter_subset_right) (himg _)

theorem iter_preimage_null (a b : ℝ) (ha : 4 ≤ a)
    (hm1 : StrictMonoOn (Fconj a b) (Iic (yl a)))
    (hm2 : StrictAntiOn (Fconj a b) (Icc (yl a) (yr a)))
    (hm3 : StrictMonoOn (Fconj a b) (Ici (yr a))) :
    ∀ (n : ℕ) (N : Set ℝ), volume N = 0 → volume ((Fconj a b)^[n] ⁻¹' N) = 0
  | 0, N, hN => by simpa using hN
  | n + 1, N, hN => by
    rw [Function.iterate_succ, Set.preimage_comp]
    exact preimage_null a b ha hm1 hm2 hm3 _ (iter_preimage_null a b ha hm1 hm2 hm3 n N hN)

theorem iter_inv (f : ℝ → ℝ) (B : Set ℝ) (h : f ⁻¹' B = B) : ∀ n : ℕ, f^[n] ⁻¹' B = B
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ, Set.preimage_comp, iter_inv f B h n, h]

theorem enter (a b : ℝ) (ha : 0 < a)
    (h1l : Fconj a b (yr a) < yl a) (hlf : yl a < yf a b) (hfr : yf a b < yr a)
    (hr5 : yr a < Fconj a b (yl a)) (hFf : Fconj a b (yf a b) = yf a b)
    (hm1 : StrictMonoOn (Fconj a b) (Iic (yl a)))
    (hm3 : StrictMonoOn (Fconj a b) (Ici (yr a))) (y : ℝ) :
    ∃ n : ℕ, (Fconj a b)^[n] y ∈ Icc (Fconj a b (yr a)) (Fconj a b (yl a)) := by
  set p0 := Fconj a b (yr a)
  set p5 := Fconj a b (yl a)
  have hσf : σ a (yf a b) = b := by
    have := hFf; rw [F_eq] at this; linarith
  set c1 := σ a p5 - b
  set c2 := b - σ a p0
  have hc1 : 0 < c1 := by
    have := σ_strictMono ha (show yf a b < p5 by linarith); linarith
  have hc2 : 0 < c2 := by
    have := σ_strictMono ha (show p0 < yf a b by linarith); linarith
  set c := min c1 c2
  have hc : 0 < c := lt_min hc1 hc2
  have main : ∀ N : ℕ, ∀ y : ℝ, y ≤ p5 + N * c → p0 - N * c ≤ y →
      ∃ n : ℕ, (Fconj a b)^[n] y ∈ Icc p0 p5 := by
    intro N
    induction N with
    | zero => intro y h1 h2; exact ⟨0, by simp at h1 h2; exact ⟨h2, h1⟩⟩
    | succ N ih =>
      intro y h1 h2
      push_cast at h1 h2
      by_cases hK : y ∈ Icc p0 p5
      · exact ⟨0, hK⟩
      have hFy : Fconj a b y ≤ p5 + N * c ∧ p0 - N * c ≤ Fconj a b y := by
        rcases not_and_or.1 hK with hy | hy
        · push Not at hy
          have hyl : y ≤ yl a := by linarith
          have hup : Fconj a b y ≤ p5 := hm1.monotoneOn hyl (le_refl (yl a)) hyl
          have hσ := (σ_strictMono ha).monotone hy.le
          have hcc : c ≤ c2 := min_le_right _ _
          rw [F_eq] at hup ⊢
          have hN : (0 : ℝ) ≤ N * c := by positivity
          constructor <;> nlinarith
        · push Not at hy
          have hyr : yr a ≤ y := by linarith
          have hlo : p0 ≤ Fconj a b y := hm3.monotoneOn (le_refl (yr a)) hyr hyr
          have hσ := (σ_strictMono ha).monotone hy.le
          have hcc : c ≤ c1 := min_le_left _ _
          rw [F_eq] at hlo ⊢
          have hN : (0 : ℝ) ≤ N * c := by positivity
          constructor <;> nlinarith
      obtain ⟨n, hn⟩ := ih _ hFy.1 hFy.2
      exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩
  obtain ⟨N, hN⟩ := exists_nat_ge ((|y| + |p0| + |p5|) / c)
  rw [div_le_iff₀ hc] at hN
  apply main N y
  · nlinarith [le_abs_self y, neg_abs_le p5, abs_nonneg p0]
  · nlinarith [neg_abs_le y, le_abs_self p0, abs_nonneg p5]

end ErgTAux

open ErgTAux NatInvMeasMWU in
theorem solution (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40)
    (hb₁ : 1 / 4 ≤ b) (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    PreErgodic (fMWI a b) (volume : Measure unitInterval) := by
  obtain ⟨hyl, hyr, h01, h1l, hlf, hf0, hr5, hFf, hm1, hm2, hm3, hK⟩ :=
    claim_5_3_2_core_facts a b ha₁ ha₂ hb₁ hb₂ h₂
  have ha0 : 0 < a := by linarith
  have ha4 : 4 ≤ a := by linarith
  have hfr : yf a b < yr a := by linarith
  set p0 := Fconj a b (yr a)
  set p5 := Fconj a b (yl a)
  have full_null : ∀ B : Set ℝ, Fconj a b ⁻¹' B = B → volume (Icc p0 p5 ∩ B) = 0 →
      volume B = 0 := by
    intro B hBinv h0
    have hsub : B ⊆ ⋃ n : ℕ, (Fconj a b)^[n] ⁻¹' (Icc p0 p5 ∩ B) := by
      intro y hy
      obtain ⟨n, hn⟩ := enter a b ha0 (h01.trans h1l) hlf hfr hr5 hFf hm1 hm3 y
      refine mem_iUnion.2 ⟨n, hn, ?_⟩
      rw [← iter_inv _ B hBinv n] at hy
      exact hy
    exact measure_mono_null hsub (measure_iUnion_null fun n =>
      iter_preimage_null a b ha4 hm1 hm2 hm3 n _ h0)
  have hσI : ∀ y, σ a y ∈ unitInterval := fun y => ⟨(σ_pos a y).le, (σ_lt_one a y).le⟩
  let g : ℝ → unitInterval := fun y => ⟨σ a y, hσI y⟩
  have hg : Continuous g := (σ_cont a).subtype_mk _
  have hgF : ∀ y, g (Fconj a b y) = fMWI a b (g y) := fun y => Subtype.ext (conj a b y).symm
  have hinvg : ∀ t : Set unitInterval, fMWI a b ⁻¹' t = t →
      Fconj a b ⁻¹' (g ⁻¹' t) = g ⁻¹' t := by
    intro t ht
    ext y
    change g (Fconj a b y) ∈ t ↔ g y ∈ t
    rw [hgF]
    exact Set.ext_iff.1 ht (g y)
  have key : ∀ t : Set unitInterval, MeasurableSet t → fMWI a b ⁻¹' t = t →
      volume (Icc p0 p5 ∩ g ⁻¹' t) = 0 → volume t = 0 := by
    intro t ht htinv h0
    have hB : MeasurableSet (g ⁻¹' t) := hg.measurable ht
    have hB0 := full_null _ (hinvg t htinv) h0
    rw [← volume_image_subtype_coe measurableSet_Icc t]
    have hsub : Subtype.val '' t ⊆ σ a '' (g ⁻¹' t) ∪ ({0} ∪ {1}) := by
      rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le x.2.1 with h | h
      · right; left; exact h.symm
      rcases eq_or_lt_of_le x.2.2 with h' | h'
      · right; right; exact h'
      left
      refine ⟨_, ?_, σ_surj a ha0 x h h'⟩
      show g _ ∈ t
      convert hx
      exact Subtype.ext (σ_surj a ha0 x h h')
    refine measure_mono_null hsub (measure_union_null ?_
      (measure_union_null (measure_singleton _) (measure_singleton _)))
    rw [vol_image a ha0 _ hB]
    exact setLIntegral_measure_zero _ _ hB0
  refine ⟨fun s hs hinv => ?_⟩
  rcases claim_5_3_2_core_ergodic a b ha₁ ha₂ hb₁ hb₂ h₂ h₃ (g ⁻¹' s) (hg.measurable hs)
    (hinvg s hinv) with h | h
  · exact Filter.eventuallyConst_set.2 (Or.inr (measure_eq_zero_iff_ae_notMem.1
      (key s hs hinv h)))
  · have hc : volume sᶜ = 0 := key sᶜ hs.compl (by rw [preimage_compl, hinv])
      (by rw [preimage_compl, ← sdiff_eq]; exact h)
    exact Filter.eventuallyConst_set.2 (Or.inl ((measure_eq_zero_iff_ae_notMem.1 hc).mono
      fun x hx => by simpa using hx))
