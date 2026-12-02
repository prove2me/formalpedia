-- Prove2me | solution 1 for SkipListConc.lemma_4_12
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T05:21:41.732169+00:00
-- url     : https://prove2.me/submissions/a612046c-70da-4157-abd1-c73553e63fa8

import Mathlib
import Definitions.hex_73.hex_d5.Def_SkipListConc_IsPromotionNoise
import Definitions.hex_7b.hex_08.Def_SkipListConc_height
import Definitions.hex_ce.hex_8d.Def_SkipListConc_Mp
import Definitions.hex_41.hex_6d.Def_SkipListConc_servedHeight
import Definitions.hex_8e.hex_ba.Def_SkipListConc_levelInfo
import Definitions.hex_75.hex_9f.Def_SkipListConc_levelWplus
import Definitions.hex_2d.hex_b4.Def_SkipListConc_scanStart
import Definitions.hex_24.hex_ac.Def_SkipListConc_levelC
import Definitions.hex_fa.hex_f8.Def_SkipListConc_levelCplus
import Theorems.hex_04.hex_cd.Thm_SkipListConc_lemma_3_6
import Theorems.hex_02.hex_77.Thm_SkipListConc_lemma_4_10
import Definitions.hex_d4.hex_ce.Def_SkipListConc_Wlev
import Definitions.hex_29.hex_d0.Def_SkipListConc_Chor
import Theorems.hex_51.hex_a4.Thm_SkipListConc_lemma_4_11

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.QCommon

open SkipListConc

noncomputable def F (p : ℝ) {K : ℕ} (c : ℕ) (w : ℝ × (ℕ → Fin K) × ℕ) : ℕ :=
  if w.1 ≤ p ^ c then c + ((w.2.1 c : ℕ) + 1) + w.2.2 else c

lemma measF_slice (p : ℝ) (K : ℕ) (c : ℕ) : Measurable (F p (K := K) c) := by
  unfold F
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_ measurable_const
  have h1 : Measurable (fun w : ℝ × (ℕ → Fin K) × ℕ => ((w.2.1 c : ℕ) + 1)) :=
    (measurable_from_top (f := fun i : Fin K => (i : ℕ) + 1)).comp
      ((measurable_pi_apply c).comp (measurable_fst.comp measurable_snd))
  exact (measurable_const.add h1).add (measurable_snd.comp measurable_snd)

lemma measF {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) (K : ℕ) (A : Ω → ℕ)
    (W : Ω → ℝ × (ℕ → Fin K) × ℕ) (hA : Measurable A) (hW : Measurable W) :
    Measurable (fun ω => F p (A ω) (W ω)) := by
  have : Measurable (fun q : ℕ × (ℝ × (ℕ → Fin K) × ℕ) => F p q.1 q.2) :=
    measurable_from_prod_countable_right (fun c => measF_slice p K c)
  exact this.comp (hA.prodMk hW)

lemma height_succ (p : ℝ) {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (i : ℕ) (ω : Ω) :
    height p ξ x (i + 2) ω = F p (height p ξ x (i + 1) ω) (ξ (x, i + 2) ω) := by
  simp only [height, F]

lemma height_meas {Ω : Type*} [m : MeasurableSpace Ω] (p : ℝ) {K : ℕ} {α : Type*}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (i : ℕ)
    (h : ∀ k, 1 ≤ k → k ≤ i → Measurable (ξ (x, k))) : Measurable (height p ξ x i) := by
  induction i with
  | zero => exact measurable_const
  | succ n ih =>
    rcases n with _ | n
    · have h1 := h 1 le_rfl le_rfl
      have h2 : Measurable (fun w : ℝ × (ℕ → Fin K) × ℕ => (((w.2.1 0 : ℕ) + 1) + w.2.2)) :=
        ((measurable_from_top (f := fun i : Fin K => (i : ℕ) + 1)).comp
          ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))).add
          (measurable_snd.comp measurable_snd)
      exact h2.comp h1
    · have h1 := ih (fun k hk1 hk2 => h k hk1 (by omega))
      have h2 := h (n + 2) (by omega) le_rfl
      have := measF p K _ _ h1 h2
      have e : height p ξ x (n + 1 + 1) = fun ω => F p (height p ξ x (n + 1) ω) (ξ (x, n + 2) ω) := by
        funext ω; exact height_succ p ξ x n ω
      rw [e]; exact this



end SkipListConc.Dev.QCommon
end

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.Mgf

open SkipListConc

lemma exp_layer (η : ℝ) (A N : ℕ) (h : A ≤ N) :
    Real.exp (η * A) = 1 + ∑ a ∈ Finset.range N,
      (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) * (if a + 1 ≤ A then 1 else 0) := by
  have h1 : ∑ a ∈ Finset.range N,
      (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) * (if a + 1 ≤ A then 1 else 0) =
      ∑ a ∈ Finset.range A, (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1
    ext a; simp; omega
  rw [h1]
  have := Finset.sum_range_sub (fun a : ℕ => Real.exp (η * (a : ℝ))) A
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, Real.exp_zero] at this
  rw [this]; ring

lemma real_sum_le (p η : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hη0 : 0 < η)
    (hη1 : η < Real.log (1 / (1 - p))) (N : ℕ) :
    1 + ∑ a ∈ Finset.range N,
      (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) * (1 - p) ^ (a + 1) ≤ Mp p η := by
  have hr : (1 - p) * Real.exp η < 1 := by
    have : Real.exp η < 1 / (1 - p) := by
      calc Real.exp η < Real.exp (Real.log (1 / (1 - p))) := Real.exp_lt_exp.2 hη1
        _ = 1 / (1 - p) := Real.exp_log (by apply div_pos one_pos; linarith)
    rw [lt_div_iff₀ (by linarith)] at this
    linarith
  have hr0 : 0 ≤ (1 - p) * Real.exp η := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hg := (hasSum_geometric_of_lt_one hr0 hr).mul_left ((Real.exp η - 1) * (1 - p))
  have hterm : ∀ a : ℕ, (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) * (1 - p) ^ (a + 1) =
      (Real.exp η - 1) * (1 - p) * ((1 - p) * Real.exp η) ^ a := by
    intro a
    rw [mul_add, mul_one, Real.exp_add, mul_pow]
    ring_nf
    rw [← Real.exp_nat_mul]
    ring_nf
  simp only [hterm]
  have hle := sum_le_hasSum (Finset.range N) (fun i _ => by
    have h1 : 0 ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
    have h2 : 0 ≤ 1 - p := by linarith
    exact mul_nonneg (mul_nonneg h1 h2) (pow_nonneg hr0 _)) hg
  have hpos : 0 < 1 - (1 - p) * Real.exp η := by linarith
  have : Mp p η = 1 + (Real.exp η - 1) * (1 - p) * (1 - (1 - p) * Real.exp η)⁻¹ := by
    unfold Mp
    field_simp
    ring
  rw [this]
  linarith

lemma mgf_of_tail (p : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (X : Ω → ℕ) (hX : Measurable X)
    (hXN : ∀ ω, X ω ≤ N) (htail : ∀ a : ℕ, P {ω | a ≤ X ω} ≤ ENNReal.ofReal (1 - p) ^ a)
    (hp0 : 0 < p) (hp1 : p < 1) (η : ℝ) (hη0 : 0 < η)
    (hη1 : η < Real.log (1 / (1 - p))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (η * (X ω : ℝ))) ∂P ≤
      ENNReal.ofReal (Mp p η) := by
  have hd : ∀ a : ℕ, 0 ≤ Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a) := by
    intro a
    have : Real.exp (η * a) ≤ Real.exp (η * ((a : ℝ) + 1)) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (η * (X ω : ℝ))) =
      1 + ∑ a ∈ Finset.range N,
        ENNReal.ofReal (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) *
        Set.indicator {ω | a + 1 ≤ X ω} (fun _ => (1 : ENNReal)) ω := by
    intro ω
    rw [exp_layer η (X ω) N (hXN ω)]
    have : ∀ a ∈ Finset.range N, 0 ≤ (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) *
        (if a + 1 ≤ X ω then (1:ℝ) else 0) := by
      intro a _
      split_ifs
      · simpa using hd a
      · simp
    rw [ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg this),
      ENNReal.ofReal_sum_of_nonneg this, ENNReal.ofReal_one]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a + 1 ≤ X ω
    · rw [if_pos h, Set.indicator_of_mem (by exact h)]; simp
    · rw [if_neg h, Set.indicator_of_notMem (by exact h)]; simp
  have hmE : ∀ a, MeasurableSet {ω | a + 1 ≤ X ω} := by
    intro a
    exact (measurableSet_le measurable_const hX)
  simp_rw [hpt]
  have hmT : ∀ a ∈ Finset.range N, Measurable (fun ω => ENNReal.ofReal
        (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) *
        Set.indicator {ω | a + 1 ≤ X ω} (fun _ => (1 : ENNReal)) ω) :=
    fun a _ => measurable_const.mul (measurable_const.indicator (hmE a))
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finset_sum (Finset.range N) hmT]
  have hstep : ∀ a ∈ Finset.range N,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) *
        Set.indicator {ω | a + 1 ≤ X ω} (fun _ => (1 : ENNReal)) ω ∂P ≤
      ENNReal.ofReal ((Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) * (1 - p) ^ (a + 1)) := by
    intro a _
    rw [lintegral_const_mul _ (measurable_const.indicator (hmE a)),
      lintegral_indicator_const (hmE a), one_mul, ENNReal.ofReal_mul (hd a), ENNReal.ofReal_pow (by linarith)]
    exact mul_le_mul_right (htail (a + 1)) _
  calc _ ≤ 1 + ∑ a ∈ Finset.range N, ENNReal.ofReal
        ((Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) * (1 - p) ^ (a + 1)) :=
        add_le_add le_rfl (Finset.sum_le_sum hstep)
    _ = ENNReal.ofReal (1 + ∑ a ∈ Finset.range N,
        (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) * (1 - p) ^ (a + 1)) := by
        have hnn : ∀ a ∈ Finset.range N,
            0 ≤ (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) * (1 - p) ^ (a + 1) :=
          fun a _ => mul_nonneg (hd a) (pow_nonneg (by linarith) _)
        rw [ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg hnn),
          ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.ofReal_one]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (real_sum_le p η hp0 hp1 hη0 hη1 N)



lemma Mp_ge_one (p η : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hη0 : 0 < η)
    (hη1 : η < Real.log (1 / (1 - p))) : 1 ≤ Mp p η := by
  have hr : (1 - p) * Real.exp η < 1 := by
    have : Real.exp η < 1 / (1 - p) := by
      calc Real.exp η < Real.exp (Real.log (1 / (1 - p))) := Real.exp_lt_exp.2 hη1
        _ = 1 / (1 - p) := Real.exp_log (by apply div_pos one_pos; linarith)
    rw [lt_div_iff₀ (by linarith)] at this
    linarith
  have h1 : 1 ≤ Real.exp η := Real.one_le_exp hη0.le
  unfold Mp
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma jensen_fin {ι : Type*} (T : Finset ι) (A : ι → ℝ) (S : ℝ) (hS0 : 0 < S)
    (hT : (T.card : ℝ) ≤ S) (η : ℝ) :
    Real.exp (η * (∑ t ∈ T, A t) / S) ≤
      ∑ t ∈ T, (1 / S) * Real.exp (η * A t) + (1 - (T.card : ℝ) / S) := by
  classical
  have hTS : (T.card : ℝ) / S ≤ 1 := (div_le_one hS0).2 hT
  let s : Finset (Option ι) := insert none (T.map Function.Embedding.some)
  have hn : (none : Option ι) ∉ T.map Function.Embedding.some := by simp
  have key := convexOn_exp.map_sum_le (t := s)
    (w := fun j => match j with | none => 1 - (T.card : ℝ) / S | some _ => 1 / S)
    (p := fun j => match j with | none => 0 | some t => η * A t)
    (by
      intro j hj
      rcases j with _ | t
      · simp; linarith
      · simp; positivity)
    (by
      simp only [s, Finset.sum_insert hn, Finset.sum_map]
      simp [Finset.sum_const, nsmul_eq_mul]
      field_simp
      ring)
    (fun _ _ => Set.mem_univ _)
  simp only [s, Finset.sum_insert hn, Finset.sum_map, Function.Embedding.some_apply, smul_eq_mul,
    mul_zero, Real.exp_zero, zero_add] at key
  have e1 : ∑ t ∈ T, (1 / S) * (η * A t) = η * (∑ t ∈ T, A t) / S := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun t _ => by ring)
  rw [e1] at key
  linarith

lemma mgf_convex {ι Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (T : Finset ι) (A : ι → Ω → ℕ) (hA : ∀ t, Measurable (A t)) (F : ℝ) (hF : 0 < F)
    (hT : (T.card : ℝ) ≤ F) (M : ℝ) (hM : 1 ≤ M) (η : ℝ)
    (hmg : ∀ t ∈ T, ∫⁻ ω, ENNReal.ofReal (Real.exp (η * (A t ω : ℝ))) ∂Q ≤ ENNReal.ofReal M) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (η * (∑ t ∈ T, (A t ω : ℝ)) / F)) ∂Q ≤
      ENNReal.ofReal (1 - (T.card : ℝ) / F + (T.card : ℝ) / F * M) := by
  have hTF : (T.card : ℝ) / F ≤ 1 := (div_le_one hF).2 hT
  have hmeasI : ∀ t ∈ T, Measurable (fun ω => ENNReal.ofReal (1 / F) *
      ENNReal.ofReal (Real.exp (η * (A t ω : ℝ)))) := by
    intro t _
    exact measurable_const.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_from_nat.comp (hA t)))))
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (η * (∑ t ∈ T, (A t ω : ℝ)) / F)) ≤
      ∑ t ∈ T, ENNReal.ofReal (1 / F) * ENNReal.ofReal (Real.exp (η * (A t ω : ℝ))) +
        ENNReal.ofReal (1 - (T.card : ℝ) / F) := by
    intro ω
    have := jensen_fin T (fun t => (A t ω : ℝ)) F hF hT η
    refine (ENNReal.ofReal_le_ofReal this).trans ?_
    have hn : ∀ t ∈ T, 0 ≤ (1 / F) * Real.exp (η * (A t ω : ℝ)) :=
      fun t _ => mul_nonneg (by positivity) (Real.exp_pos _).le
    rw [ENNReal.ofReal_add (Finset.sum_nonneg hn) (by linarith), ENNReal.ofReal_sum_of_nonneg hn]
    refine le_of_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ENNReal.ofReal_mul (by positivity)]
  calc _ ≤ ∫⁻ ω, (∑ t ∈ T, ENNReal.ofReal (1 / F) *
        ENNReal.ofReal (Real.exp (η * (A t ω : ℝ))) + ENNReal.ofReal (1 - (T.card : ℝ) / F)) ∂Q :=
        lintegral_mono hpt
    _ = ∑ t ∈ T, ENNReal.ofReal (1 / F) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (η * (A t ω : ℝ))) ∂Q +
          ENNReal.ofReal (1 - (T.card : ℝ) / F) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finset_sum T hmeasI]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        have hmg' : Measurable (fun ω => ENNReal.ofReal (Real.exp (η * (A t ω : ℝ)))) :=
          ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            (measurable_const.mul (measurable_from_nat.comp (hA t))))
        rw [lintegral_const_mul _ hmg']
    _ ≤ ∑ t ∈ T, ENNReal.ofReal (1 / F) * ENNReal.ofReal M +
        ENNReal.ofReal (1 - (T.card : ℝ) / F) := by
        gcongr with t ht
        exact hmg t ht
    _ = ENNReal.ofReal (1 - (T.card : ℝ) / F + (T.card : ℝ) / F * M) := by
        have h1 : ∑ t ∈ T, ENNReal.ofReal (1 / F) * ENNReal.ofReal M =
            ENNReal.ofReal ((T.card : ℝ) / F * M) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        rw [h1, ← ENNReal.ofReal_add (mul_nonneg (by positivity) (by linarith)) (by linarith)]
        congr 1; ring

end SkipListConc.Dev.Mgf
end

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.TailUp

def up {ι Ω : Type*} [LinearOrder ι] (e : ι → Ω → Bool) (Z : Finset ι) (ω : Ω) : ℕ :=
  (Z.filter fun y => ∀ w ∈ Z, y ≤ w → e w ω = true).card

lemma up_le_card {ι Ω : Type*} [LinearOrder ι] (e : ι → Ω → Bool) (Z : Finset ι) (ω : Ω) :
    up e Z ω ≤ Z.card := Finset.card_filter_le _ _

lemma up_insert {ι Ω : Type*} [LinearOrder ι] (e : ι → Ω → Bool) (Z : Finset ι) (m : ι)
    (hm : ∀ x ∈ Z, x < m) (ω : Ω) :
    up e (insert m Z) ω = if e m ω = true then up e Z ω + 1 else 0 := by
  classical
  have hmZ : m ∉ Z := fun h => lt_irrefl _ (hm m h)
  unfold up
  split_ifs with hb
  · have : (insert m Z).filter (fun y => ∀ w ∈ insert m Z, y ≤ w → e w ω = true) =
        insert m (Z.filter fun y => ∀ w ∈ Z, y ≤ w → e w ω = true) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hy | hy, h⟩
        · exact Or.inl hy
        · refine Or.inr ⟨hy, fun w hw hyw => h w (Or.inr hw) hyw⟩
      · rintro (rfl | ⟨hy, h⟩)
        · refine ⟨Or.inl rfl, fun w hw hyw => ?_⟩
          rcases hw with rfl | hw
          · exact hb
          · exact absurd (hm w hw) (not_lt.2 hyw)
        · refine ⟨Or.inr hy, fun w hw hyw => ?_⟩
          rcases hw with rfl | hw
          · exact hb
          · exact h w hw hyw
    rw [this, Finset.card_insert_of_notMem (fun h => hmZ (Finset.mem_filter.1 h).1)]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy h
    have hy' : y ≤ m := by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact le_rfl
      · exact (hm y hy).le
    exact hb (h m (Finset.mem_insert_self _ _) hy')

lemma meas_up {ι Ω : Type*} [LinearOrder ι] [MeasurableSpace Ω] (e : ι → Ω → Bool)
    (Z : Finset ι) (hZ : ∀ w ∈ Z, Measurable (e w)) : Measurable (fun ω => up e Z ω) := by
  classical
  have : (fun ω => up e Z ω) = fun ω => ∑ y ∈ Z, if (∀ w ∈ Z, y ≤ w → e w ω = true) then 1 else 0 := by
    funext ω
    unfold up
    rw [Finset.card_filter]
  rw [this]
  refine Finset.measurable_sum _ (fun y _ => ?_)
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {ω | ∀ w ∈ Z, y ≤ w → e w ω = true} = ⋂ w ∈ Z, {ω | y ≤ w → e w ω = true} := by
    ext ω; simp
  rw [this]
  refine Finset.measurableSet_biInter _ (fun w hw => ?_)
  by_cases hyw : y ≤ w
  · simp only [hyw, true_implies]
    exact (hZ w hw) (measurableSet_singleton true)
  · simp [hyw]

lemma tail_up {ι Ω : Type*} [LinearOrder ι] [mΩ : MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (e : ι → Ω → Bool) (he : ∀ i, Measurable (e i))
    (hind : iIndepFun e Q) (q : ℝ) :
    ∀ Z : Finset ι, (∀ m ∈ Z, Q {ω | e m ω = true} ≤ ENNReal.ofReal q) → ∀ a : ℕ,
      Q {ω | a ≤ up e Z ω} ≤ ENNReal.ofReal q ^ a := by
  classical
  intro Z
  induction Z using Finset.induction_on_max with
  | empty =>
    intro _ a
    cases a with
    | zero => simp
    | succ a =>
      have : {ω | a + 1 ≤ up e (∅ : Finset ι) ω} = ∅ := by
        ext ω; simp [up]
      rw [this]; simp
  | insert m Z hm ih =>
    intro hq a
    cases a with
    | zero => simp
    | succ a =>
      have hqm := hq m (Finset.mem_insert_self _ _)
      have hqZ : ∀ x ∈ Z, Q {ω | e x ω = true} ≤ ENNReal.ofReal q :=
        fun x hx => hq x (Finset.mem_insert_of_mem hx)
      have hset : {ω | a + 1 ≤ up e (insert m Z) ω} =
          {ω | e m ω = true} ∩ {ω | a ≤ up e Z ω} := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, up_insert e Z m hm ω]
        split_ifs with hb
        · simp [hb]
        · simp [hb]
      have hm' : iIndep (fun i => MeasurableSpace.comap (e i) (inferInstance : MeasurableSpace Bool)) Q :=
        hind
      have hle : ∀ i, MeasurableSpace.comap (e i) (inferInstance : MeasurableSpace Bool) ≤ mΩ :=
        fun i => (he i).comap_le
      have hdisj : Disjoint ({m} : Set ι) (↑Z : Set ι) := by
        rw [Set.disjoint_left]
        intro x hx hxZ
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact lt_irrefl _ (hm x hxZ)
      have hI := indep_iSup_of_disjoint hle hm' hdisj
      let M1 : MeasurableSpace Ω := ⨆ i ∈ ({m} : Set ι), MeasurableSpace.comap (e i) inferInstance
      let M2 : MeasurableSpace Ω := ⨆ i ∈ (↑Z : Set ι), MeasurableSpace.comap (e i) inferInstance
      have h1 : MeasurableSet[M1] {ω | e m ω = true} := by
        have : Measurable[M1] (e m) :=
          Measurable.mono (comap_measurable (e m))
            (le_iSup₂ (f := fun i (_ : i ∈ ({m} : Set ι)) =>
              MeasurableSpace.comap (e i) (inferInstance : MeasurableSpace Bool)) m rfl) le_rfl
        exact this (measurableSet_singleton true)
      have h2 : MeasurableSet[M2] {ω | a ≤ up e Z ω} := by
        have hZm : ∀ w ∈ Z, Measurable[M2] (e w) := fun w hw =>
          Measurable.mono (comap_measurable (e w))
            (le_iSup₂ (f := fun i (_ : i ∈ (↑Z : Set ι)) =>
              MeasurableSpace.comap (e i) (inferInstance : MeasurableSpace Bool)) w hw) le_rfl
        have := @meas_up ι Ω _ M2 e Z hZm
        exact @measurableSet_le ℕ Ω _ _ _ M2 _ _ _ _ _ measurable_const this
      rw [hset, (Indep_iff _ _ _).1 hI _ _ h1 h2, pow_succ, mul_comm]
      exact mul_le_mul' (ih hqZ a) hqm

end SkipListConc.Dev.TailUp
end

section
namespace SkipListConc.Dev.L410

/-- The height of `y` at time `t` as read from level information `F`. -/
noncomputable def rd {α : Type*} [LinearOrder α] (σ : List α)
    (F : (z : σ.toFinset) → Fin (σ.count (z : α) + 1) → ℕ) (t : ℕ) (y : α) : ℕ :=
  if hy : y ∈ σ.toFinset then
    F ⟨y, hy⟩ ⟨(σ.take t).count y,
      Nat.lt_succ_of_le ((List.take_sublist _ _).count_le y)⟩
  else 0

lemma rd_levelInfo (p : ℝ) {K : ℕ} {α Ω : Type*} [LinearOrder α]
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (σ : List α) (m : ℕ) (ω : Ω) (t : ℕ) (y : α)
    (hy : y ∈ σ.toFinset) :
    rd σ (SkipListConc.levelInfo p ξ σ m ω) t y = min (SkipListConc.heightAt p ξ σ t y ω) m := by
  simp [rd, hy, SkipListConc.levelInfo, SkipListConc.truncTraj, SkipListConc.heightAt,
    SkipListConc.opCount]

lemma present_sub {α : Type*} [LinearOrder α] (σ : List α) (t : ℕ) :
    SkipListConc.presentAt σ t ⊆ σ.toFinset := by
  intro y hy
  unfold SkipListConc.presentAt at hy
  exact List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hy))

lemma get_mem {α : Type*} [LinearOrder α] (σ : List α) (t : Fin σ.length) :
    σ.get t ∈ σ.toFinset := List.mem_toFinset.2 (List.get_mem _ _)

lemma levelSteps_congr {α : Type*} [LinearOrder α] (S : Finset α) (h h' : α → ℕ) (x : α) (ℓ : ℕ)
    (H : ∀ y ∈ S, (ℓ ≤ h y ↔ ℓ ≤ h' y) ∧ (h y ≤ ℓ ↔ h' y ≤ ℓ)) :
    SkipListConc.levelSteps S h x ℓ = SkipListConc.levelSteps S h' x ℓ := by
  unfold SkipListConc.levelSteps
  congr 1
  apply Finset.filter_congr
  intro y hy
  have h1 := (H y hy).1
  refine and_congr Iff.rfl (and_congr h1 ?_)
  apply forall_congr'; intro w
  apply forall_congr'; intro hw
  rw [(H w hw).2]

end SkipListConc.Dev.L410

namespace SkipListConc

end SkipListConc
end

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.Atom

open SkipListConc

variable {α : Type*} [LinearOrder α]

/-- the items at height at least `ℓ` to the left of the target of charge `t`, as read from `v` -/
noncomputable def Zt (σ : List α) (v : (z : σ.toFinset) → Fin (σ.count (z : α) + 1) → ℕ)
    (ℓ : ℕ) (t : Fin σ.length) : Finset {y // y ∈ σ.toFinset} :=
  ((presentAt σ t).filter (fun y => y ≤ σ.get t ∧ ℓ ≤ Dev.L410.rd σ v t y)).subtype
    (fun y => y ∈ σ.toFinset)

noncomputable def eT {K : ℕ} {Ω : Type*} (p : ℝ) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (σ : List α) (ℓ : ℕ) (t : Fin σ.length) (z : {y // y ∈ σ.toFinset}) (ω : Ω) : Bool :=
  decide (heightAt p ξ σ t (z : α) ω ≤ ℓ)

lemma gap_eq {K : ℕ} {Ω : Type*} (p : ℝ) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (σ : List α) (ℓ : ℕ) (t : Fin σ.length) (ω : Ω) :
    gapA p ξ σ ℓ t ω =
      Dev.TailUp.up (eT p ξ σ ℓ t) (Zt σ (levelInfo p ξ σ ℓ ω) ℓ t) ω := by
  classical
  unfold gapA levelSteps Dev.TailUp.up
  have hrd : ∀ y ∈ presentAt σ t,
      Dev.L410.rd σ (levelInfo p ξ σ ℓ ω) t y = min (heightAt p ξ σ t y ω) ℓ :=
    fun y hy => Dev.L410.rd_levelInfo p ξ σ ℓ ω t y (Dev.L410.present_sub σ t hy)
  symm
  apply Finset.card_bij (fun (y : {y // y ∈ σ.toFinset}) _ => (y : α))
  · intro y hy
    simp only [Finset.mem_filter, Zt, Finset.mem_subtype] at hy ⊢
    obtain ⟨⟨hyS, hyx, hyl⟩, hall⟩ := hy
    rw [hrd _ hyS] at hyl
    refine ⟨hyS, hyx, by omega, fun w hw hyw hwx => ?_⟩
    by_cases hlw : ℓ ≤ heightAt p ξ σ t w ω
    · have hwS : w ∈ σ.toFinset := Dev.L410.present_sub σ t hw
      have := hall ⟨w, hwS⟩ (by
        simp only [Zt, Finset.mem_subtype, Finset.mem_filter]
        exact ⟨hw, hwx, by rw [hrd _ hw]; omega⟩) hyw
      simpa [eT] using this
    · omega
  · intro a b _ _ h
    exact Subtype.ext h
  · intro y hy
    simp only [Finset.mem_filter] at hy
    obtain ⟨hyS, hyx, hyl, hall⟩ := hy
    have hyσ : y ∈ σ.toFinset := Dev.L410.present_sub σ t hyS
    refine ⟨⟨y, hyσ⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Zt, Finset.mem_subtype]
    refine ⟨⟨hyS, hyx, by rw [hrd _ hyS]; omega⟩, fun w hw hyw => ?_⟩
    simpa [eT] using hall w.1 hw.1 hyw hw.2.1

lemma meas_levelInfo {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ℝ)
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : ∀ i, Measurable (ξ i)) (σ : List α) (ℓ : ℕ) :
    Measurable (levelInfo p ξ σ ℓ) := by
  refine measurable_pi_lambda _ (fun y => measurable_pi_lambda _ (fun j => ?_))
  exact (Dev.QCommon.height_meas p ξ (y : α) j (fun k _ _ => hξ _)).min measurable_const

lemma meas_heightAt {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ℝ)
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : ∀ i, Measurable (ξ i)) (σ : List α)
    (t : ℕ) (y : α) : Measurable (fun ω => heightAt p ξ σ t y ω) :=
  Dev.QCommon.height_meas p ξ y _ (fun k _ _ => hξ _)

lemma atom (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : IsPromotionNoise p K μJ P ξ) (σ : List α)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < Real.log (1 / (1 - p)))
    (hF : 1 ≤ σ.length) (ω₀ : Ω)
    (hv : P (levelInfo p ξ σ ℓ ⁻¹' {levelInfo p ξ σ ℓ ω₀}) ≠ 0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (η * (levelCplus p ξ σ ℓ ω : ℝ) / σ.length))
        ∂(ProbabilityTheory.cond P (levelInfo p ξ σ ℓ ⁻¹' {levelInfo p ξ σ ℓ ω₀})) ≤
      ENNReal.ofReal (Real.exp ((Mp p η - 1) * (levelWplus p ξ σ ℓ ω₀ : ℝ) / σ.length)) := by
  classical
  haveI := hξ.isProbabilityMeasure
  set v := levelInfo p ξ σ ℓ ω₀ with hvdef
  have hLev := meas_levelInfo p ξ hξ.measurable σ ℓ
  have hSv : MeasurableSet (levelInfo p ξ σ ℓ ⁻¹' {v}) := hLev (measurableSet_singleton _)
  set Q := ProbabilityTheory.cond P (levelInfo p ξ σ ℓ ⁻¹' {v}) with hQ
  haveI : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure hv
  obtain ⟨-, h36ii, h36iii⟩ := lemma_3_6 p hp0 hp1 K hK P μJ ξ hξ σ ℓ hℓ
  obtain ⟨hind36, -⟩ := h36ii v hv
  set T : Finset (Fin σ.length) :=
    Finset.univ.filter (fun t => servedHeight p ξ σ t ω₀ ≤ ℓ - 1) with hT
  have hrdv : ∀ t y, y ∈ σ.toFinset →
      Dev.L410.rd σ v t y = min (heightAt p ξ σ t y ω₀) ℓ := fun t y hy =>
    Dev.L410.rd_levelInfo p ξ σ ℓ ω₀ t y hy
  -- independence of the indicators under Q
  have hindE : ∀ t : Fin σ.length, iIndepFun (eT p ξ σ ℓ t) Q := by
    intro t
    have := hind36.comp (fun (z : σ.toFinset) (f : Fin (σ.count (z : α) + 1) → ℕ) =>
      decide (f ⟨opCount σ (z : α) t, Nat.lt_succ_of_le
        ((List.take_sublist _ _).count_le _)⟩ ≤ ℓ)) (fun z => measurable_of_countable _)
    exact this
  have he : ∀ t z, Measurable (eT p ξ σ ℓ t z) := by
    intro t z
    unfold eT
    exact (measurable_from_top (f := fun b : ℕ => decide (b ≤ ℓ))).comp
      (meas_heightAt p ξ hξ.measurable σ t z)
  have hprob : ∀ t ∈ T, ∀ z ∈ Zt σ v ℓ t,
      Q {ω | eT p ξ σ ℓ t z ω = true} ≤ ENNReal.ofReal (1 - p) := by
    intro t ht z hz
    have hz' : (z : α) ∈ presentAt σ t ∧ (z : α) ≤ σ.get t ∧ ℓ ≤ Dev.L410.rd σ v t z := by
      simpa [Zt, Finset.mem_subtype] using hz
    obtain ⟨hzS, hzx, hzl⟩ := hz'
    have hxσ : σ.get t ∈ σ.toFinset := Dev.L410.get_mem σ t
    have hxrd : Dev.L410.rd σ v t (σ.get t) ≤ ℓ - 1 := by
      rw [hrdv t _ hxσ]
      have : servedHeight p ξ σ t ω₀ ≤ ℓ - 1 := (Finset.mem_filter.1 ht).2
      unfold servedHeight at this
      omega
    have hzx' : (z : α) ≠ σ.get t := by
      intro h; rw [h] at hzl; omega
    have hj0 : 1 ≤ opCount σ (z : α) t := by
      have hy := hzS
      unfold presentAt at hy
      rw [List.mem_toFinset, List.take_succ, List.getElem?_eq_getElem t.2] at hy
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | hy
      · exact List.count_pos_iff.2 hy
      · exact absurd hy hzx'
    have hrz : Dev.L410.rd σ v t z = v z ⟨opCount σ (z : α) t, Nat.lt_succ_of_le
        ((List.take_sublist _ _).count_le _)⟩ := by
      simp [Dev.L410.rd, opCount]
    have hvz : v z ⟨opCount σ (z : α) t, Nat.lt_succ_of_le
        ((List.take_sublist _ _).count_le _)⟩ = ℓ := by
      have h1 : v z ⟨opCount σ (z : α) t, Nat.lt_succ_of_le
        ((List.take_sublist _ _).count_le _)⟩ ≤ ℓ := by
        rw [← hrz, hrdv t _ z.2]; exact min_le_right _ _
      omega
    have h3 := h36iii z ⟨opCount σ (z : α) t, Nat.lt_succ_of_le
        ((List.take_sublist _ _).count_le _)⟩ hj0 v hv hvz
    have hHm : MeasurableSet {ω | ℓ + 1 ≤ height p ξ (z : α) (opCount σ (z : α) t) ω} :=
      (meas_heightAt p ξ hξ.measurable σ t z) measurableSet_Ici
    have hc : {ω | eT p ξ σ ℓ t z ω = true} =
        {ω | ℓ + 1 ≤ height p ξ (z : α) (opCount σ (z : α) t) ω}ᶜ := by
      ext ω
      simp only [eT, heightAt, Set.mem_setOf_eq, decide_eq_true_eq, Set.mem_compl_iff]
      by_cases h : height p ξ (z : α) (opCount σ (z : α) t) ω ≤ ℓ
      · simp [h]
      · simp [h]
    rw [hc, prob_compl_eq_one_sub hHm]
    calc 1 - Q {ω | ℓ + 1 ≤ height p ξ (z : α) (opCount σ (z : α) t) ω}
        ≤ 1 - ENNReal.ofReal p := tsub_le_tsub_left h3 _
      _ = ENNReal.ofReal (1 - p) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp0.le]
  have hbound : ∀ t, Dev.TailUp.up (eT p ξ σ ℓ t) (Zt σ v ℓ t) ≤ fun _ => σ.length := by
    intro t ω
    calc _ ≤ (Zt σ v ℓ t).card := Dev.TailUp.up_le_card _ _ _
      _ ≤ (σ.toFinset.attach).card := Finset.card_le_card (fun y _ => Finset.mem_attach _ _)
      _ = σ.toFinset.card := Finset.card_attach
      _ ≤ σ.length := List.toFinset_card_le σ
  have hmg : ∀ t ∈ T, ∫⁻ ω, ENNReal.ofReal (Real.exp (η *
      (Dev.TailUp.up (eT p ξ σ ℓ t) (Zt σ v ℓ t) ω : ℝ))) ∂Q ≤ ENNReal.ofReal (Mp p η) := by
    intro t ht
    refine Dev.Mgf.mgf_of_tail p Q σ.length _ (Dev.TailUp.meas_up _ _ (fun w _ => he t w))
      (hbound t) ?_ hp0 hp1 η hη0 hη1
    exact Dev.TailUp.tail_up Q (eT p ξ σ ℓ t) (he t) (hindE t) (1 - p) (Zt σ v ℓ t)
      (fun z hz => hprob t ht z hz)
  have hFpos : (0 : ℝ) < σ.length := by exact_mod_cast hF
  have hTcard : (T.card : ℝ) ≤ σ.length := by
    have : T.card ≤ σ.length := by
      calc T.card ≤ (Finset.univ : Finset (Fin σ.length)).card := Finset.card_le_univ _
        _ = σ.length := by simp
    exact_mod_cast this
  have hM1 := Dev.Mgf.Mp_ge_one p η hp0 hp1 hη0 hη1
  have hconv := Dev.Mgf.mgf_convex Q T
    (fun t => Dev.TailUp.up (eT p ξ σ ℓ t) (Zt σ v ℓ t))
    (fun t => Dev.TailUp.meas_up _ _ (fun w _ => he t w)) (σ.length : ℝ) hFpos hTcard (Mp p η)
    hM1 η hmg
  -- replace C⁺ by the sum on the atom
  have hae : ∀ᵐ ω ∂Q, ω ∈ levelInfo p ξ σ ℓ ⁻¹' {v} := ProbabilityTheory.ae_cond_mem hSv
  have hCeq : ∀ ω ∈ levelInfo p ξ σ ℓ ⁻¹' {v}, (levelCplus p ξ σ ℓ ω : ℝ) =
      ∑ t ∈ T, (Dev.TailUp.up (eT p ξ σ ℓ t) (Zt σ v ℓ t) ω : ℝ) := by
    intro ω hω
    have hωv : levelInfo p ξ σ ℓ ω = v := hω
    unfold levelCplus
    have hfil : (Finset.univ.filter fun t : Fin σ.length => servedHeight p ξ σ t ω ≤ ℓ - 1) = T := by
      apply Finset.filter_congr
      intro t _
      have h1 := Dev.L410.rd_levelInfo p ξ σ ℓ ω t (σ.get t) (Dev.L410.get_mem σ t)
      rw [hωv, hrdv t _ (Dev.L410.get_mem σ t)] at h1
      unfold servedHeight
      omega
    rw [hfil, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [gap_eq, hωv]
  have hint : ∫⁻ ω, ENNReal.ofReal (Real.exp (η * (levelCplus p ξ σ ℓ ω : ℝ) / σ.length)) ∂Q =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (η * (∑ t ∈ T, (Dev.TailUp.up (eT p ξ σ ℓ t) (Zt σ v ℓ t) ω : ℝ))
        / σ.length)) ∂Q := by
    refine lintegral_congr_ae (hae.mono fun ω hω => ?_)
    beta_reduce
    rw [hCeq ω hω]
  rw [hint]
  refine hconv.trans (ENNReal.ofReal_le_ofReal ?_)
  have hW : (levelWplus p ξ σ ℓ ω₀ : ℝ) = T.card := by
    unfold levelWplus; rfl
  rw [hW]
  have := Real.add_one_le_exp ((Mp p η - 1) * (T.card : ℝ) / σ.length)
  have e : 1 - (T.card : ℝ) / σ.length + (T.card : ℝ) / σ.length * Mp p η =
      (Mp p η - 1) * (T.card : ℝ) / σ.length + 1 := by ring
  rw [e]; exact this

end SkipListConc.Dev.Atom
end

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.Atoms

lemma sum_atoms {Ω V : Type*} [MeasurableSpace Ω] (P : Measure Ω) [MeasurableSpace V]
    [Countable V] [MeasurableSingletonClass V] (Φ : Ω → V) (hΦ : Measurable Φ)
    (f : Ω → ENNReal) :
    ∫⁻ ω, f ω ∂P = ∑' v, ∫⁻ ω in Φ ⁻¹' {v}, f ω ∂P := by
  have h := lintegral_iUnion (μ := P) (s := fun v : V => Φ ⁻¹' {v})
    (fun v => hΦ (measurableSet_singleton v))
    (fun a b hab => by
      rw [Function.onFun, Set.disjoint_left]
      intro x hx hy
      exact hab (by simpa using hx.symm.trans hy)) f
  have hU : (⋃ v : V, Φ ⁻¹' {v}) = Set.univ := by
    ext x; simp
  rw [hU, Measure.restrict_univ] at h
  exact h

lemma restrict_eq_cond {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (S : Set Ω) (hS : MeasurableSet S) (h0 : P S ≠ 0) (h : Ω → ENNReal) :
    ∫⁻ ω in S, h ω ∂P = P S * ∫⁻ ω, h ω ∂(ProbabilityTheory.cond P S) := by
  have hne : P S ≠ ⊤ := measure_ne_top _ _
  have : P.restrict S = P S • ProbabilityTheory.cond P S := by
    unfold ProbabilityTheory.cond
    rw [smul_smul, ENNReal.mul_inv_cancel h0 hne, one_smul]
  rw [this, lintegral_smul_measure]
  rfl

end SkipListConc.Dev.Atoms
end

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.Super

open SkipListConc

variable {α : Type*} [LinearOrder α]

/-- `f` is determined by the level information `F_k`. -/
def Det {K : ℕ} {Ω β : Type*} (p : ℝ) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (σ : List α)
    (k : ℕ) (f : Ω → β) : Prop :=
  ∃ g : ((z : σ.toFinset) → Fin (σ.count (z : α) + 1) → ℕ) → β, ∀ ω, f ω = g (levelInfo p ξ σ k ω)

lemma Det.mono {K : ℕ} {Ω β : Type*} {p : ℝ} {ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ} {σ : List α}
    {k k' : ℕ} (hk : k ≤ k') {f : Ω → β} (h : Det p ξ σ k f) : Det p ξ σ k' f := by
  obtain ⟨g, hg⟩ := h
  refine ⟨fun w => g (fun y j => min (w y j) k), fun ω => ?_⟩
  rw [hg ω]
  congr 1
  funext y j
  simp only [levelInfo, truncTraj]
  omega

lemma Det.comp2 {K : ℕ} {Ω β γ δ : Type*} {p : ℝ} {ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ}
    {σ : List α} {k : ℕ} {f : Ω → β} {g : Ω → γ} (φ : β → γ → δ) (hf : Det p ξ σ k f)
    (hg : Det p ξ σ k g) : Det p ξ σ k (fun ω => φ (f ω) (g ω)) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨fun w => φ (a w) (b w), fun ω => by beta_reduce; rw [ha, hb]⟩

lemma Det.map {K : ℕ} {Ω β γ : Type*} {p : ℝ} {ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ}
    {σ : List α} {k : ℕ} {f : Ω → β} (φ : β → γ) (hf : Det p ξ σ k f) :
    Det p ξ σ k (fun ω => φ (f ω)) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨fun w => φ (a w), fun ω => by beta_reduce; rw [ha]⟩

lemma Det.prod {K : ℕ} {Ω : Type*} {p : ℝ} {ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ} {σ : List α}
    {k : ℕ} (s : Finset ℕ) (X : ℕ → Ω → ℝ) (h : ∀ ℓ ∈ s, Det p ξ σ k (X ℓ)) :
    Det p ξ σ k (fun ω => ∏ ℓ ∈ s, X ℓ ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun ω => by simp⟩
  | insert a s ha ih =>
    have h1 := ih (fun ℓ hℓ => h ℓ (Finset.mem_insert_of_mem hℓ))
    have h2 := Det.comp2 (fun x y : ℝ => x * y) (h a (Finset.mem_insert_self _ _)) h1
    convert h2 using 1
    funext ω
    rw [Finset.prod_insert ha]

lemma Det.measurable {K : ℕ} {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {p : ℝ} {ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ} {σ : List α} {k : ℕ}
    (hξ : ∀ i, Measurable (ξ i)) {f : Ω → β} (h : Det p ξ σ k f) : Measurable f := by
  obtain ⟨g, hg⟩ := h
  have : f = fun ω => g (levelInfo p ξ σ k ω) := funext hg
  rw [this]
  exact (measurable_of_countable g).comp (Dev.Atom.meas_levelInfo p ξ hξ σ k)

/-- the one-level factor -/
noncomputable def Xl (p η : ℝ) {K : ℕ} {Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (σ : List α) (ℓ : ℕ) (ω : Ω) : ℝ :=
  Real.exp (η * (levelCplus p ξ σ ℓ ω : ℝ) / σ.length -
    (Mp p η - 1) * (levelWplus p ξ σ ℓ ω : ℝ) / σ.length)

lemma Xl_det (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (η : ℝ) {K : ℕ} {Ω : Type*}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (σ : List α) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Det p ξ σ (ℓ + 1) (Xl p η ξ σ ℓ) := by
  obtain ⟨⟨_, ⟨gW, hgW⟩, _⟩, ⟨gC, hgC⟩, _⟩ := lemma_4_10 p hp0 hp1 ξ σ ℓ hℓ ℓ hℓ le_rfl
  have hW : Det p ξ σ (ℓ + 1) (fun ω => (levelWplus p ξ σ ℓ ω : ℝ)) :=
    Det.map (fun n : ℕ => (n : ℝ)) (Det.mono (Nat.le_succ ℓ) ⟨gW, hgW⟩)
  have hC : Det p ξ σ (ℓ + 1) (fun ω => (levelCplus p ξ σ ℓ ω : ℝ)) :=
    Det.map (fun n : ℕ => (n : ℝ)) ⟨gC, hgC⟩
  exact Det.comp2 (fun c w : ℝ => Real.exp (η * c / σ.length - (Mp p η - 1) * w / σ.length)) hC hW

lemma step (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : IsPromotionNoise p K μJ P ξ) (σ : List α)
    (hF : 1 ≤ σ.length) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (η : ℝ) (hη0 : 0 < η)
    (hη1 : η < Real.log (1 / (1 - p)))
    (G : ((z : σ.toFinset) → Fin (σ.count (z : α) + 1) → ℕ) → ENNReal) :
    ∫⁻ ω, ENNReal.ofReal (Xl p η ξ σ ℓ ω) * G (levelInfo p ξ σ ℓ ω) ∂P ≤
      ∫⁻ ω, G (levelInfo p ξ σ ℓ ω) ∂P := by
  classical
  haveI := hξ.isProbabilityMeasure
  have hLev := Dev.Atom.meas_levelInfo p ξ hξ.measurable σ ℓ
  rw [Dev.Atoms.sum_atoms P (levelInfo p ξ σ ℓ) hLev,
    Dev.Atoms.sum_atoms P (levelInfo p ξ σ ℓ) hLev (fun ω => G (levelInfo p ξ σ ℓ ω))]
  refine ENNReal.tsum_le_tsum (fun v => ?_)
  by_cases h0 : P (levelInfo p ξ σ ℓ ⁻¹' {v}) = 0
  · have : P.restrict (levelInfo p ξ σ ℓ ⁻¹' {v}) = 0 := Measure.restrict_eq_zero.2 h0
    simp [this]
  · obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero h0
    have hω₀' : levelInfo p ξ σ ℓ ω₀ = v := hω₀
    subst hω₀'
    set S := levelInfo p ξ σ ℓ ⁻¹' {levelInfo p ξ σ ℓ ω₀} with hSdef
    have hSv : MeasurableSet S := hLev (measurableSet_singleton _)
    obtain ⟨⟨_, ⟨gW, hgW⟩, _⟩, ⟨gC, hgC⟩, _⟩ := lemma_4_10 p hp0 hp1 ξ σ ℓ hℓ ℓ hℓ le_rfl
    have hWc : ∀ ω ∈ S, levelWplus p ξ σ ℓ ω = levelWplus p ξ σ ℓ ω₀ := by
      intro ω hω
      have hω' : levelInfo p ξ σ ℓ ω = levelInfo p ξ σ ℓ ω₀ := hω
      rw [hgW ω, hgW ω₀, hω']
    have hCm : Measurable (fun ω => (levelCplus p ξ σ ℓ ω : ℝ)) :=
      Det.measurable hξ.measurable (Det.map (fun n : ℕ => (n : ℝ)) (⟨gC, hgC⟩ :
        Det p ξ σ (ℓ + 1) (levelCplus p ξ σ ℓ)))
    set w : ℝ := (levelWplus p ξ σ ℓ ω₀ : ℝ) with hw
    set c : ENNReal := ENNReal.ofReal (Real.exp (-((Mp p η - 1) * w / σ.length))) with hc
    have hX : ∀ ω ∈ S, ENNReal.ofReal (Xl p η ξ σ ℓ ω) * G (levelInfo p ξ σ ℓ ω) =
        c * G (levelInfo p ξ σ ℓ ω₀) *
          ENNReal.ofReal (Real.exp (η * (levelCplus p ξ σ ℓ ω : ℝ) / σ.length)) := by
      intro ω hω
      have hω' : levelInfo p ξ σ ℓ ω = levelInfo p ξ σ ℓ ω₀ := hω
      rw [hω']
      unfold Xl
      rw [hWc ω hω, sub_eq_add_neg, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      simp only [hc, hw]
      ring
    have hGc : ∀ ω ∈ S, G (levelInfo p ξ σ ℓ ω) = G (levelInfo p ξ σ ℓ ω₀) := by
      intro ω hω
      have hω' : levelInfo p ξ σ ℓ ω = levelInfo p ξ σ ℓ ω₀ := hω
      rw [hω']
    rw [setLIntegral_congr_fun hSv (fun ω hω => hX ω hω),
      setLIntegral_congr_fun hSv (fun ω hω => hGc ω hω), setLIntegral_const]
    have hmeasE : Measurable (fun ω => ENNReal.ofReal (Real.exp (η * (levelCplus p ξ σ ℓ ω : ℝ) /
        σ.length))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((measurable_const.mul hCm).div_const _))
    rw [lintegral_const_mul _ hmeasE, Dev.Atoms.restrict_eq_cond P S hSv h0]
    have hat := Dev.Atom.atom p hp0 hp1 K hK P μJ ξ hξ σ ℓ hℓ η hη0 hη1 hF ω₀ h0
    have hcc : c * ENNReal.ofReal (Real.exp ((Mp p η - 1) * (levelWplus p ξ σ ℓ ω₀ : ℝ) /
        σ.length)) = 1 := by
      rw [hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← hw]
      simp
    calc c * G (levelInfo p ξ σ ℓ ω₀) * (P S * ∫⁻ ω, ENNReal.ofReal
          (Real.exp (η * (levelCplus p ξ σ ℓ ω : ℝ) / σ.length)) ∂(ProbabilityTheory.cond P S))
        ≤ c * G (levelInfo p ξ σ ℓ ω₀) * (P S * ENNReal.ofReal (Real.exp ((Mp p η - 1) *
            (levelWplus p ξ σ ℓ ω₀ : ℝ) / σ.length))) := by gcongr
      _ = G (levelInfo p ξ σ ℓ ω₀) * P S * (c * ENNReal.ofReal (Real.exp ((Mp p η - 1) *
            (levelWplus p ξ σ ℓ ω₀ : ℝ) / σ.length))) := by ring
      _ = G (levelInfo p ξ σ ℓ ω₀) * P S := by rw [hcc, mul_one]
      _ = G (levelInfo p ξ σ ℓ ω₀) * P S := rfl

lemma super (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : IsPromotionNoise p K μJ P ξ) (σ : List α)
    (hF : 1 ≤ σ.length) (η : ℝ) (hη0 : 0 < η) (hη1 : η < Real.log (1 / (1 - p))) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (∏ ℓ ∈ Finset.Icc 1 k, Xl p η ξ σ ℓ ω) ∂P ≤ 1 := by
  haveI := hξ.isProbabilityMeasure
  induction k with
  | zero => simp
  | succ k ih =>
    have hdet : Det p ξ σ (k + 1) (fun ω => ∏ ℓ ∈ Finset.Icc 1 k, Xl p η ξ σ ℓ ω) :=
      Det.prod _ _ (fun ℓ hℓ => by
        have hℓ' := Finset.mem_Icc.1 hℓ
        exact Det.mono (by omega) (Xl_det p hp0 hp1 η ξ σ ℓ hℓ'.1))
    obtain ⟨g, hg⟩ := hdet
    have h1 : ∀ ω, ENNReal.ofReal (∏ ℓ ∈ Finset.Icc 1 (k + 1), Xl p η ξ σ ℓ ω) =
        ENNReal.ofReal (Xl p η ξ σ (k + 1) ω) *
          ENNReal.ofReal (g (levelInfo p ξ σ (k + 1) ω)) := by
      intro ω
      rw [Finset.prod_Icc_succ_top (by omega), ← hg ω, mul_comm,
        ENNReal.ofReal_mul (by unfold Xl; exact (Real.exp_pos _).le)]
    simp_rw [h1]
    have h2 := step p hp0 hp1 K hK P μJ ξ hξ σ hF (k + 1) (by omega) η hη0 hη1
      (fun w => ENNReal.ofReal (g w))
    refine h2.trans (le_trans (le_of_eq ?_) ih)
    refine lintegral_congr (fun ω => ?_)
    rw [← hg ω]

end SkipListConc.Dev.Super
end

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.L412

open SkipListConc

variable {α : Type*} [LinearOrder α]

lemma markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) (hY : Measurable Y)
    (B : ℝ) (hB : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ ≤ ENNReal.ofReal B) (c : ℝ) (hc : 0 < c) :
    μ {ω | c ≤ Y ω} ≤ ENNReal.ofReal (B / c) := by
  have h1 := mul_meas_ge_le_lintegral₀ (μ := μ) (f := fun ω => ENNReal.ofReal (Y ω))
    (ENNReal.measurable_ofReal.comp hY).aemeasurable (ENNReal.ofReal c)
  have h2 : μ {ω | c ≤ Y ω} ≤ μ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (Y ω)} :=
    measure_mono (fun ω hω => ENNReal.ofReal_le_ofReal hω)
  have h3 : ENNReal.ofReal c * μ {ω | c ≤ Y ω} ≤ ENNReal.ofReal B :=
    (by gcongr : ENNReal.ofReal c * μ {ω | c ≤ Y ω} ≤ ENNReal.ofReal c * μ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (Y ω)}).trans (h1.trans hB)
  rw [ENNReal.ofReal_div_of_pos hc]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hc)) (Or.inl ENNReal.ofReal_ne_top)]
  rwa [mul_comm]

lemma gapA_le {K : ℕ} {Ω : Type*} (p : ℝ) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (σ : List α)
    (ℓ : ℕ) (t : Fin σ.length) (ω : Ω) : gapA p ξ σ ℓ t ω ≤ σ.length := by
  unfold gapA levelSteps
  calc _ ≤ (presentAt σ t).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ (σ.take (t + 1)).length := by
        unfold presentAt; exact List.toFinset_card_le _
    _ ≤ σ.length := by simp

lemma meas_A {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ℝ)
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : ∀ i, Measurable (ξ i)) (σ : List α)
    (t : Fin σ.length) :
    Measurable (fun ω => gapA p ξ σ (servedHeight p ξ σ t ω) t ω) := by
  classical
  have hx : σ.get t ∈ presentAt σ t := by
    unfold presentAt
    rw [List.mem_toFinset]
    have : t.1 < (σ.take (t.1 + 1)).length := by simp
    have := List.getElem_mem this
    simpa [List.getElem_take] using this
  let Pi0 : Ω → (↥(presentAt σ t) → ℕ) := fun ω y => heightAt p ξ σ t (y : α) ω
  have hPi0 : Measurable Pi0 := measurable_pi_lambda _ (fun y => Dev.Atom.meas_heightAt p ξ hξ σ t y)
  let G : (↥(presentAt σ t) → ℕ) → ℕ := fun f =>
    levelSteps (presentAt σ t) (fun y => if hy : y ∈ presentAt σ t then f ⟨y, hy⟩ else 0)
      (σ.get t) (f ⟨σ.get t, hx⟩)
  have hG : Measurable G := measurable_of_countable G
  have : (fun ω => gapA p ξ σ (servedHeight p ξ σ t ω) t ω) = fun ω => G (Pi0 ω) := by
    funext ω
    unfold gapA G
    simp only [Pi0, servedHeight]
    apply Dev.L410.levelSteps_congr
    intro y hy
    simp [hy]
  rw [this]
  exact hG.comp hPi0

lemma mgf_A {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hK : 1 ≤ K) (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : IsPromotionNoise p K μJ P ξ) (σ : List α)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < Real.log (1 / (1 - p))) (t : Fin σ.length) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (η * (gapA p ξ σ (servedHeight p ξ σ t ω) t ω : ℝ))) ∂P ≤
      ENNReal.ofReal (Real.exp η * Mp p η) := by
  haveI := hξ.isProbabilityMeasure
  set A : Ω → ℕ := fun ω => gapA p ξ σ (servedHeight p ξ σ t ω) t ω with hA
  have hAm : Measurable A := meas_A p ξ hξ.measurable σ t
  have hA'm : Measurable (fun ω => A ω - 1) := hAm.sub_const 1
  have htail : ∀ a : ℕ, P {ω | a ≤ A ω - 1} ≤ ENNReal.ofReal (1 - p) ^ a := by
    intro a
    cases a with
    | zero => simp
    | succ a =>
      have h := lemma_4_11 p hp0 hp1 K hK P μJ ξ hξ σ t (a + 1 + 1) (by omega)
      have hset : {ω | a + 1 ≤ A ω - 1} ⊆ {ω | a + 1 + 1 ≤ gapA p ξ σ (servedHeight p ξ σ t ω) t ω} := by
        intro ω hω; simp only [Set.mem_setOf_eq, hA] at hω ⊢; omega
      refine (measure_mono hset).trans (h.trans (le_of_eq ?_))
      rw [Nat.add_sub_cancel, ENNReal.ofReal_pow (by linarith)]
  have hbd : ∀ ω, A ω - 1 ≤ σ.length := fun ω =>
    (Nat.sub_le _ _).trans (gapA_le p ξ σ _ t ω)
  have h1 := Dev.Mgf.mgf_of_tail p P σ.length (fun ω => A ω - 1) hA'm hbd htail hp0 hp1 η hη0 hη1
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (η * (A ω : ℝ))) ≤
      ENNReal.ofReal (Real.exp η) * ENNReal.ofReal (Real.exp (η * ((A ω - 1 : ℕ) : ℝ))) := by
    intro ω
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    have : (A ω : ℝ) ≤ ((A ω - 1 : ℕ) : ℝ) + 1 := by
      have : A ω ≤ (A ω - 1) + 1 := by omega
      exact_mod_cast this
    nlinarith
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (η * (A ω : ℝ))) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp η) *
          ENNReal.ofReal (Real.exp (η * ((A ω - 1 : ℕ) : ℝ))) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp η) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (η * ((A ω - 1 : ℕ) : ℝ))) ∂P := by
        rw [lintegral_const_mul]
        exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (measurable_from_nat.comp hA'm)))
    _ ≤ ENNReal.ofReal (Real.exp η) * ENNReal.ofReal (Mp p η) := by gcongr
    _ = _ := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

lemma levelC_split {K : ℕ} {Ω : Type*} (p : ℝ) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (σ : List α) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (ω : Ω) :
    levelC p ξ σ ℓ ω = levelCplus p ξ σ ℓ ω +
      ∑ t : Fin σ.length, if servedHeight p ξ σ t ω = ℓ then gapA p ξ σ ℓ t ω else 0 := by
  unfold levelC levelCplus
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases h1 : servedHeight p ξ σ t ω ≤ ℓ - 1
  · have h2 : servedHeight p ξ σ t ω ≤ ℓ := by omega
    have h3 : ¬ servedHeight p ξ σ t ω = ℓ := by omega
    simp [h1, h2, h3]
  · by_cases h2 : servedHeight p ξ σ t ω = ℓ
    · have h3 : servedHeight p ξ σ t ω ≤ ℓ := by omega
      have h4 : ¬ ℓ ≤ ℓ - 1 := by omega
      simp [h1, h2, h3, h4]
    · have h3 : ¬ servedHeight p ξ σ t ω ≤ ℓ := by omega
      simp [h1, h2, h3]

lemma Chor_le {K : ℕ} {Ω : Type*} (p : ℝ) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (σ : List α) (L : ℕ) (ω : Ω) :
    Chor p ξ σ L ω ≤ ∑ ℓ ∈ Finset.Icc 1 L, levelCplus p ξ σ ℓ ω +
      ∑ t : Fin σ.length, gapA p ξ σ (servedHeight p ξ σ t ω) t ω := by
  unfold Chor
  rw [Finset.sum_congr rfl (fun ℓ hℓ => levelC_split p ξ σ ℓ (Finset.mem_Icc.1 hℓ).1 ω),
    Finset.sum_add_distrib]
  gcongr
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun t _ => ?_)
  rw [Finset.sum_ite_eq]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

lemma prod_Xl {K : ℕ} {Ω : Type*} (p η : ℝ) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (σ : List α)
    (L : ℕ) (ω : Ω) :
    ∏ ℓ ∈ Finset.Icc 1 L, Dev.Super.Xl p η ξ σ ℓ ω =
      Real.exp (η * (∑ ℓ ∈ Finset.Icc 1 L, (levelCplus p ξ σ ℓ ω : ℝ)) / σ.length -
        (Mp p η - 1) * (∑ ℓ ∈ Finset.Icc 1 L, (levelWplus p ξ σ ℓ ω : ℝ)) / σ.length) := by
  unfold Dev.Super.Xl
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]

lemma Wplus_le {K : ℕ} {Ω : Type*} (p : ℝ) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (σ : List α)
    (L : ℕ) (ω : Ω) :
    ∑ ℓ ∈ Finset.Icc 1 L, levelWplus p ξ σ ℓ ω ≤ Wlev p ξ σ L ω := by
  unfold Wlev
  refine Finset.sum_le_sum (fun ℓ _ => ?_)
  unfold levelWplus levelW
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  omega

end SkipListConc.Dev.L412

namespace SkipListConc

open MeasureTheory ProbabilityTheory

theorem chk_lemma_4_12 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K)
    {α Ω : Type*} [LinearOrder α] [MeasurableSpace Ω] (P : Measure Ω)
    (μJ : Measure (ℕ → Fin K)) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (hξ : IsPromotionNoise p K μJ P ξ) (σ : List α) (L : ℕ) (hL : 1 ≤ L) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < Real.log (1 / (1 - p))) (u : ℝ) (hu : 1 ≤ u) :
    P {ω | (Mp p η - 1) / η * (Wlev p ξ σ L ω : ℝ) +
          (2 + 2 * Real.log 2 + Real.log (Mp p η) + η) / η * (σ.length : ℝ) * u <
        (Chor p ξ σ L ω : ℝ)} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  haveI hP := hξ.isProbabilityMeasure
  by_cases hF : σ.length = 0
  · have hσ : σ = [] := List.length_eq_zero_iff.1 hF
    subst hσ
    have : {ω | (Mp p η - 1) / η * (Wlev p ξ [] L ω : ℝ) +
          (2 + 2 * Real.log 2 + Real.log (Mp p η) + η) / η * (([] : List α).length : ℝ) * u <
        (Chor p ξ [] L ω : ℝ)} = ∅ := by
      ext ω
      simp [Wlev, Chor, levelW, levelC]
    rw [this]; simp
  have hF1 : 1 ≤ σ.length := Nat.one_le_iff_ne_zero.2 hF
  have hFpos : (0 : ℝ) < σ.length := by exact_mod_cast hF1
  set M := Mp p η with hMdef
  have hM1 : 1 ≤ M := Dev.Mgf.Mp_ge_one p η hp0 hp1 hη0 hη1
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2' : Real.log 2 = Real.log 2 := rfl
  have hu0 : 0 < u := by linarith
  -- the two bad events
  set Fr : ℝ := (σ.length : ℝ) with hFr
  let Cp : Ω → ℝ := fun ω => ∑ ℓ ∈ Finset.Icc 1 L, (levelCplus p ξ σ ℓ ω : ℝ)
  let Wp : Ω → ℝ := fun ω => ∑ ℓ ∈ Finset.Icc 1 L, (levelWplus p ξ σ ℓ ω : ℝ)
  let C0 : Ω → ℝ := fun ω => ∑ t : Fin σ.length, (gapA p ξ σ (servedHeight p ξ σ t ω) t ω : ℝ)
  let aThr : Ω → ℝ := fun ω => (M - 1) / η * (Wlev p ξ σ L ω : ℝ) + Fr / η * (u + Real.log 2)
  let bThr : ℝ := Fr / η * (η + Real.log M + u + Real.log 2)
  have hsub : {ω | (M - 1) / η * (Wlev p ξ σ L ω : ℝ) +
          (2 + 2 * Real.log 2 + Real.log M + η) / η * Fr * u < (Chor p ξ σ L ω : ℝ)} ⊆
      {ω | aThr ω < Cp ω} ∪ {ω | bThr < C0 ω} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hcon hω
    obtain ⟨h1, h2⟩ := hcon
    have hch : (Chor p ξ σ L ω : ℝ) ≤ Cp ω + C0 ω := by
      have := Dev.L412.Chor_le p ξ σ L ω
      have h' : ((Chor p ξ σ L ω : ℕ) : ℝ) ≤ (((∑ ℓ ∈ Finset.Icc 1 L, levelCplus p ξ σ ℓ ω +
          ∑ t : Fin σ.length, gapA p ξ σ (servedHeight p ξ σ t ω) t ω : ℕ)) : ℝ) :=
        by exact_mod_cast this
      simpa [Cp, C0, Nat.cast_add, Nat.cast_sum] using h'
    set c : ℝ := 2 * Real.log 2 + Real.log M + η with hc
    have hc0 : 0 ≤ c := by rw [hc]; linarith
    have e : ((M - 1) / η * (Wlev p ξ σ L ω : ℝ) + (2 + 2 * Real.log 2 + Real.log M + η) / η * Fr * u)
        - (aThr ω + bThr) = Fr / η * (c * (u - 1)) := by
      simp only [aThr, bThr, hc]
      field_simp
      ring
    have hpos : 0 ≤ Fr / η * (c * (u - 1)) :=
      mul_nonneg (div_nonneg hFpos.le hη0.le) (mul_nonneg hc0 (by linarith))
    linarith
  have hHalf : ENNReal.ofReal (Real.exp (-u) / 2) + ENNReal.ofReal (Real.exp (-u) / 2) =
      ENNReal.ofReal (Real.exp (-u)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  -- first event: the gaps above the served levels
  have hA : P {ω | aThr ω < Cp ω} ≤ ENNReal.ofReal (Real.exp (-u) / 2) := by
    have hYm : Measurable (fun ω => ∏ ℓ ∈ Finset.Icc 1 L, Dev.Super.Xl p η ξ σ ℓ ω) :=
      Dev.Super.Det.measurable hξ.measurable
        (Dev.Super.Det.prod (k := L + 1) _ _ (fun ℓ hℓ => by
          have hℓ' := Finset.mem_Icc.1 hℓ
          exact Dev.Super.Det.mono (by omega) (Dev.Super.Xl_det p hp0 hp1 η ξ σ ℓ hℓ'.1)))
    have hYint := Dev.Super.super p hp0 hp1 K hK P μJ ξ hξ σ hF1 η hη0 hη1 L
    have hmk := Dev.L412.markov P (fun ω => ∏ ℓ ∈ Finset.Icc 1 L, Dev.Super.Xl p η ξ σ ℓ ω) hYm 1
      (by simpa using hYint) (2 * Real.exp u) (by positivity)
    refine le_trans (measure_mono ?_) (hmk.trans (le_of_eq ?_))
    · intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      rw [Dev.L412.prod_Xl]
      have hW : Wp ω ≤ (Wlev p ξ σ L ω : ℝ) := by
        have := Dev.L412.Wplus_le p ξ σ L ω
        simp only [Wp]
        exact_mod_cast this
      have h1 : η * aThr ω / Fr < η * Cp ω / Fr :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hω hη0) hFpos
      have h2 : (M - 1) * Wp ω / Fr ≤ (M - 1) * (Wlev p ξ σ L ω : ℝ) / Fr :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by linarith)) hFpos.le
      have h3 : η * aThr ω / Fr = (M - 1) * (Wlev p ξ σ L ω : ℝ) / Fr + (u + Real.log 2) := by
        simp only [aThr]
        field_simp
      have h4 : 2 * Real.exp u = Real.exp (u + Real.log 2) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
      rw [h4]
      apply Real.exp_le_exp.2
      change u + Real.log 2 ≤ η * Cp ω / Fr - (M - 1) * Wp ω / Fr
      linarith
    · congr 1
      rw [Real.exp_neg]
      field_simp
  -- second event: the gaps on the served levels
  have hB : P {ω | bThr < C0 ω} ≤ ENNReal.ofReal (Real.exp (-u) / 2) := by
    set M' : ℝ := Real.exp η * M with hM'
    have hexp1 : 1 ≤ Real.exp η := Real.one_le_exp hη0.le
    have hM'1 : 1 ≤ M' := by rw [hM']; nlinarith
    have hM'pos : 0 < M' := by linarith
    have hAm : ∀ t : Fin σ.length, Measurable (fun ω => (gapA p ξ σ (servedHeight p ξ σ t ω) t ω)) :=
      fun t => Dev.L412.meas_A p ξ hξ.measurable σ t
    have hmgf := Dev.Mgf.mgf_convex P (Finset.univ : Finset (Fin σ.length))
      (fun t ω => gapA p ξ σ (servedHeight p ξ σ t ω) t ω) hAm Fr hFpos (by simp [hFr]) M' hM'1 η
      (fun t _ => Dev.L412.mgf_A p hp0 hp1 hK P μJ ξ hξ σ η hη0 hη1 t)
    have hcard : ((Finset.univ : Finset (Fin σ.length)).card : ℝ) = Fr := by simp [hFr]
    rw [hcard, div_self hFpos.ne', one_mul, sub_self, zero_add] at hmgf
    have hC0m : Measurable C0 := by
      refine Finset.measurable_sum _ (fun t _ => ?_)
      exact measurable_from_nat.comp (hAm t)
    have hYm : Measurable (fun ω => Real.exp (η * C0 ω / Fr)) :=
      Real.measurable_exp.comp ((measurable_const.mul hC0m).div_const _)
    have hmk := Dev.L412.markov P (fun ω => Real.exp (η * C0 ω / Fr)) hYm M' hmgf
      (2 * M' * Real.exp u) (by positivity)
    refine le_trans (measure_mono ?_) (hmk.trans (le_of_eq ?_))
    · intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      have h1 : η * bThr / Fr < η * C0 ω / Fr :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hω hη0) hFpos
      have h3 : η * bThr / Fr = η + Real.log M + u + Real.log 2 := by
        simp only [bThr]
        field_simp
      have h4 : 2 * M' * Real.exp u = Real.exp (η + Real.log M + u + Real.log 2) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hMpos,
          Real.exp_log (by norm_num), hM']
        ring
      rw [h4]
      apply Real.exp_le_exp.2
      linarith
    · congr 1
      rw [Real.exp_neg]
      field_simp
  calc _ ≤ P ({ω | aThr ω < Cp ω} ∪ {ω | bThr < C0 ω}) := measure_mono hsub
    _ ≤ P {ω | aThr ω < Cp ω} + P {ω | bThr < C0 ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-u) / 2) + ENNReal.ofReal (Real.exp (-u) / 2) := add_le_add hA hB
    _ = _ := hHalf

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_lemma_4_12 := @SkipListConc.chk_lemma_4_12
