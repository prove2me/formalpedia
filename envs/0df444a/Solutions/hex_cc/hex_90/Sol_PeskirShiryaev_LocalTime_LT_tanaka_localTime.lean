-- Prove2me | solution 1 for PeskirShiryaev.LocalTime.LT.tanaka_localTime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:54:45.260056+00:00
-- url     : https://prove2.me/submissions/1b338bdd-cdca-4093-bbf8-45cb3d04c5e2

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic
import Theorems.hex_19.hex_b4.Thm_PeskirShiryaev_LocalTime_LT_integrableOn_of_bound
import Theorems.hex_13.hex_79.Thm_PeskirShiryaev_LocalTime_LT_continuous_clockIntegral
import Theorems.hex_21.hex_6b.Thm_PeskirShiryaev_LocalTime_LT_adapted_clockIntegral
import Theorems.hex_61.hex_e2.Thm_PeskirShiryaev_LocalTime_LT_isProgressive_comp
import Theorems.hex_79.hex_7d.Thm_PeskirShiryaev_LocalTime_LT_isStochInt_limit
import Theorems.hex_f3.hex_97.Thm_PeskirShiryaev_LocalTime_LT_exists_isStochInt_cont
import Theorems.hex_3f.hex_c5.Thm_PeskirShiryaev_LocalTime_LT_isStochInt_unique
import Theorems.hex_ff.hex_0e.Thm_PeskirShiryaev_LocalTime_LT_isStochInt_linear
import Theorems.hex_ae.hex_d7.Thm_PeskirShiryaev_LocalTime_LT_ito_time_indep

section

open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

lemma tim_add {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} {F G : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (hg : TendstoInMeasure P g l G) :
    TendstoInMeasure P (fun i ω => f i ω + g i ω) l (fun ω => F ω + G ω) := by
  rw [tendstoInMeasure_iff_dist] at *
  intro ε hε
  have h1 := hf (ε / 2) (by positivity)
  have h2 := hg (ε / 2) (by positivity)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    (fun i => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Real.dist_eq, Set.mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  have := abs_add_le (f i ω - F ω) (g i ω - G ω)
  have e : f i ω + g i ω - (F ω + G ω) = (f i ω - F ω) + (g i ω - G ω) := by ring
  rw [e] at hω
  linarith [hcon.1, hcon.2]

lemma tim_const_mul {ι : Type*} {l : Filter ι} {f : ι → Ω → ℝ} {F : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (c : ℝ) :
    TendstoInMeasure P (fun i ω => c * f i ω) l (fun ω => c * F ω) := by
  rcases eq_or_ne c 0 with hc | hc
  · subst hc; simp only [zero_mul]
    rw [tendstoInMeasure_iff_dist]; intro ε hε
    simp [not_le.mpr hε]; exact tendsto_const_nhds
  rw [tendstoInMeasure_iff_dist] at *
  intro ε hε
  have hc' : 0 < |c| := abs_pos.mpr hc
  refine (hf (ε / |c|) (by positivity)).congr fun i => ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Real.dist_eq]
  rw [← mul_sub, abs_mul, div_le_iff₀ hc', mul_comm]

lemma tim_sub {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} {F G : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (hg : TendstoInMeasure P g l G) :
    TendstoInMeasure P (fun i ω => f i ω - g i ω) l (fun ω => F ω - G ω) := by
  have := tim_add hf (tim_const_mul hg (-1))
  simpa [sub_eq_add_neg] using this

lemma tim_const {ι : Type*} {l : Filter ι} (F : Ω → ℝ) :
    TendstoInMeasure P (fun _ : ι => F) l F := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε; simp [not_le.mpr hε]; exact tendsto_const_nhds

lemma tim_congr_eventually {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} {F : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (h : ∀ᶠ i in l, ∀ ω, f i ω = g i ω) :
    TendstoInMeasure P g l F := by
  rw [tendstoInMeasure_iff_dist] at *
  intro ε hε
  refine (hf ε hε).congr' ?_
  filter_upwards [h] with i hi
  simp only [hi]

lemma tim_nonneg [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {F : Ω → ℝ}
    (hf : TendstoInMeasure P f atTop F) (hpos : ∀ n ω, 0 ≤ f n ω) : ∀ᵐ ω ∂P, 0 ≤ F ω := by
  obtain ⟨ns, -, hns⟩ := hf.exists_seq_tendsto_ae
  filter_upwards [hns] with ω hω
  exact ge_of_tendsto' hω fun n => hpos _ ω

lemma tim_mul_left [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {F : Ω → ℝ} (G : Ω → ℝ)
    (hfm : ∀ n, AEStronglyMeasurable (f n) P) (hGm : AEStronglyMeasurable G P)
    (hf : TendstoInMeasure P f atTop F) :
    TendstoInMeasure P (fun n ω => G ω * f n ω) atTop (fun ω => G ω * F ω) := by
  have hm : ∀ n, AEStronglyMeasurable (fun ω => G ω * f n ω) P := fun n => hGm.mul (hfm n)
  rw [exists_seq_tendstoInMeasure_atTop_iff hm]
  intro ns hns
  obtain ⟨ns', hns', h⟩ := (hf.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  filter_upwards [h] with ω hω
  exact tendsto_const_nhds.mul hω

end EthierKurtz.ItoAux

end

section

open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

noncomputable def qvSum (N : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, (N (((k : ℝ≥0) + 1) * s / n) ω - N ((k : ℝ≥0) * s / n) ω) ^ 2

lemma qvSum_nonneg (N : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (n : ℕ) (ω : Ω) : 0 ≤ qvSum N s n ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma qvSum_zero (N : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : qvSum N 0 n ω = 0 := by
  unfold qvSum; simp

lemma qvSum_mono_commensurable (N : ℝ≥0 → Ω → ℝ) (a b c m : ℕ) (hab : a ≤ b) (ha : 0 < a)
    (ω : Ω) : qvSum N ((a : ℝ≥0) / (c + 1)) (a * (m + 1)) ω ≤
      qvSum N ((b : ℝ≥0) / (c + 1)) (b * (m + 1)) ω := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hpt : ∀ (x : ℕ) (hx : 0 < x) (k : ℝ≥0), k * ((x : ℝ≥0) / (c + 1)) / ((x * (m + 1) : ℕ) : ℝ≥0)
      = k / ((c + 1) * (m + 1)) := by
    intro x hx k
    have hx' : (x : ℝ≥0) ≠ 0 := by exact_mod_cast hx.ne'
    push_cast
    field_simp
  unfold qvSum
  simp only [hpt a ha, hpt b hb]
  have hsub : range (a * (m + 1)) ⊆ range (b * (m + 1)) :=
    Finset.range_subset_range.mpr (Nat.mul_le_mul_right _ hab)
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

lemma monotone_of_rat {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (h : ∀ a b c : ℕ, a ≤ b → f ((a : ℝ≥0) / (c + 1)) ≤ f ((b : ℝ≥0) / (c + 1))) :
    Monotone f := by
  intro s t hst
  set d : ℕ → ℝ≥0 := fun j => ((⌊s * (j + 1)⌋₊ : ℕ) : ℝ≥0) / (j + 1)
  set e : ℕ → ℝ≥0 := fun j => ((⌈t * (j + 1)⌉₊ : ℕ) : ℝ≥0) / (j + 1)
  have hde : ∀ j, f (d j) ≤ f (e j) := by
    intro j
    apply h
    have h1 : (⌊s * (j + 1)⌋₊ : ℝ≥0) ≤ s * (j + 1) := Nat.floor_le (by positivity)
    have h2 : t * (j + 1) ≤ (⌈t * (j + 1)⌉₊ : ℝ≥0) := Nat.le_ceil _
    have : (⌊s * (j + 1)⌋₊ : ℝ≥0) ≤ (⌈t * (j + 1)⌉₊ : ℝ≥0) :=
      h1.trans ((mul_le_mul_of_nonneg_right hst (by positivity)).trans h2)
    exact_mod_cast this
  have hd : Tendsto d atTop (𝓝 s) := by
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun j : ℕ => (s : ℝ) - 1 / ((j : ℝ) + 1))
      (h := fun _ => (s : ℝ)) ?_ tendsto_const_nhds (fun j => ?_) (fun j => ?_)
    · simpa using (tendsto_const_nhds (x := (s : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have := Nat.lt_floor_add_one (s * (j + 1))
      have h' : (s : ℝ) * ((j : ℝ) + 1) < ((⌊s * (j + 1)⌋₊ : ℝ≥0) : ℝ) + 1 := by exact_mod_cast this
      simp only [d, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hj]
      push_cast at h' ⊢
      nlinarith
    · have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have := Nat.floor_le (a := s * (j + 1)) (by positivity)
      have h' : ((⌊s * (j + 1)⌋₊ : ℝ≥0) : ℝ) ≤ (s : ℝ) * ((j : ℝ) + 1) := by exact_mod_cast this
      simp only [d, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      rw [div_le_iff₀ hj]
      push_cast at h' ⊢
      linarith
  have he : Tendsto e atTop (𝓝 t) := by
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (t : ℝ))
      (h := fun j : ℕ => (t : ℝ) + 1 / ((j : ℝ) + 1)) tendsto_const_nhds ?_ (fun j => ?_) (fun j => ?_)
    · simpa using (tendsto_const_nhds (x := (t : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have := Nat.le_ceil (t * (j + 1))
      have h' : (t : ℝ) * ((j : ℝ) + 1) ≤ ((⌈t * (j + 1)⌉₊ : ℝ≥0) : ℝ) := by exact_mod_cast this
      simp only [e, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      rw [le_div_iff₀ hj]
      push_cast at h' ⊢
      linarith
    · have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have := Nat.ceil_lt_add_one (a := t * (j + 1)) (by positivity)
      have h' : ((⌈t * (j + 1)⌉₊ : ℝ≥0) : ℝ) < (t : ℝ) * ((j : ℝ) + 1) + 1 := by exact_mod_cast this
      simp only [e, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      rw [div_le_iff₀ hj, add_mul, one_div, inv_mul_cancel₀ hj.ne']
      push_cast at h' ⊢
      linarith
  exact le_of_tendsto_of_tendsto ((hf.tendsto s).comp hd) ((hf.tendsto t).comp he)
    (Eventually.of_forall hde)

end EthierKurtz.ItoAux

end

section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace PeskirShiryaev.LocalTime.LT.LAux

noncomputable def prim (φ : ℝ → ℝ) (y : ℝ) : ℝ := ∫ u in (0 : ℝ)..y, φ u

structure Profile (φ : ℝ → ℝ) (b : ℝ) : Prop where
  cont : Continuous φ
  nonneg : ∀ y, 0 ≤ φ y
  even : ∀ y, φ (-y) = φ y
  supp : ∀ y, b ≤ |y| → φ y = 0
  bpos : 0 < b
  le_one : ∀ y, φ y ≤ 1

variable {φ : ℝ → ℝ} {b : ℝ}

lemma Profile.hasDerivAt_prim (h : Profile φ b) (y : ℝ) : HasDerivAt (prim φ) (φ y) y :=
  (h.cont.integral_hasStrictDerivAt 0 y).hasDerivAt

lemma continuous_prim_of {g : ℝ → ℝ} (hg : Continuous g) : Continuous (prim g) :=
  continuous_iff_continuousAt.2 fun y =>
    (hg.integral_hasStrictDerivAt 0 y).hasDerivAt.continuousAt

lemma Profile.continuous_prim (h : Profile φ b) : Continuous (prim φ) :=
  continuous_prim_of h.cont

lemma prim_zero (φ : ℝ → ℝ) : prim φ 0 = 0 := intervalIntegral.integral_same

lemma prim_add (hφ : Continuous φ) (x y : ℝ) :
    prim φ y = prim φ x + ∫ u in x..y, φ u := by
  unfold prim
  rw [intervalIntegral.integral_add_adjacent_intervals (hφ.intervalIntegrable 0 x)
    (hφ.intervalIntegrable x y)]

lemma Profile.prim_mono (h : Profile φ b) : Monotone (prim φ) := by
  intro x y hxy
  rw [prim_add h.cont x y]
  have : 0 ≤ ∫ u in x..y, φ u := intervalIntegral.integral_nonneg hxy (fun u _ => h.nonneg u)
  linarith

lemma Profile.prim_neg (h : Profile φ b) (y : ℝ) : prim φ (-y) = - prim φ y := by
  have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := y) φ
  have h2 : (∫ x in (0:ℝ)..y, φ (-x)) = ∫ x in (0:ℝ)..y, φ x :=
    intervalIntegral.integral_congr (fun x _ => h.even x)
  rw [h2, neg_zero] at h1
  unfold prim; rw [intervalIntegral.integral_symm (-y) 0, ← h1]

lemma Profile.prim_of_ge (h : Profile φ b) {y : ℝ} (hy : b ≤ y) : prim φ y = prim φ b := by
  rw [prim_add h.cont b y]
  have : (∫ u in b..y, φ u) = ∫ u in b..y, (0 : ℝ) := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [Set.uIcc_of_le hy] at hu
    exact h.supp u (hu.1.trans (le_abs_self u))
  rw [this, intervalIntegral.integral_zero, add_zero]

noncomputable def kh (φ : ℝ → ℝ) (b : ℝ) : ℝ := prim φ b

lemma Profile.kh_nonneg (h : Profile φ b) : 0 ≤ kh φ b := by
  have := h.prim_mono h.bpos.le; rw [prim_zero] at this; exact this

lemma Profile.prim_le (h : Profile φ b) (y : ℝ) : prim φ y ≤ kh φ b := by
  rcases le_total y b with hy | hy
  · exact h.prim_mono hy
  · exact (h.prim_of_ge hy).le

lemma Profile.abs_prim_le (h : Profile φ b) (y : ℝ) : |prim φ y| ≤ kh φ b := by
  rw [abs_le]; refine ⟨?_, h.prim_le y⟩
  have := h.prim_le (-y); rw [h.prim_neg] at this; linarith

lemma Profile.prim_eq_sign (h : Profile φ b) {y : ℝ} (hy : b ≤ |y|) :
    prim φ y = kh φ b * Real.sign y := by
  rcases le_or_gt 0 y with h0 | h0
  · rw [abs_of_nonneg h0] at hy
    rw [Real.sign_of_pos (lt_of_lt_of_le h.bpos hy), mul_one]; exact h.prim_of_ge hy
  · rw [abs_of_neg h0] at hy
    rw [Real.sign_of_neg h0, mul_neg_one]
    have := h.prim_of_ge hy; rw [h.prim_neg] at this; unfold kh; linarith

lemma Profile.abs_prim2_le (h : Profile φ b) (y : ℝ) :
    |prim (prim φ) y| ≤ kh φ b * |y| := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
    (C := kh φ b) (f := prim φ) (fun x _ => by rw [Real.norm_eq_abs]; exact h.abs_prim_le x)
  simpa [prim, Real.norm_eq_abs] using this

lemma Profile.prim2_approx (h : Profile φ b) (y : ℝ) :
    abs (prim (prim φ) y - kh φ b * |y|) ≤ 2 * kh φ b * b := by
  have hk := h.kh_nonneg
  have hb := h.bpos
  rcases le_or_gt |y| b with hy | hy
  · have h1 := h.abs_prim2_le y
    have h2 : kh φ b * |y| ≤ kh φ b * b := mul_le_mul_of_nonneg_left hy hk
    have h3 : 0 ≤ kh φ b * |y| := mul_nonneg hk (abs_nonneg y)
    rw [abs_le] at h1 ⊢; constructor <;> nlinarith [h1.1, h1.2]
  · have hc := h.continuous_prim
    have hFb := h.abs_prim2_le b
    have hFb' := h.abs_prim2_le (-b)
    rw [abs_of_pos hb] at hFb
    rw [abs_neg, abs_of_pos hb] at hFb'
    rcases le_or_gt 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hy ⊢
      rw [prim_add hc b y]
      have : (∫ u in b..y, prim φ u) = ∫ u in b..y, kh φ b := by
        refine intervalIntegral.integral_congr (fun u hu => ?_)
        rw [Set.uIcc_of_le hy.le] at hu
        exact h.prim_of_ge hu.1
      rw [this, intervalIntegral.integral_const, smul_eq_mul]
      rw [abs_le] at hFb ⊢; constructor <;> nlinarith [hFb.1, hFb.2]
    · rw [abs_of_neg h0] at hy ⊢
      rw [prim_add hc (-b) y]
      have : (∫ u in (-b)..y, prim φ u) = ∫ u in (-b)..y, -kh φ b := by
        refine intervalIntegral.integral_congr (fun u hu => ?_)
        rw [Set.uIcc_of_ge (by linarith)] at hu
        have := h.prim_of_ge (y := -u) (by linarith [hu.2])
        rw [h.prim_neg] at this; unfold kh; linarith
      rw [this, intervalIntegral.integral_const, smul_eq_mul]
      rw [abs_le] at hFb' ⊢; constructor <;> nlinarith [hFb'.1, hFb'.2]

noncomputable def fe (φ : ℝ → ℝ) (ε : ℝ) (y : ℝ) : ℝ := ε * prim (prim φ) (y / ε)
noncomputable def fe' (φ : ℝ → ℝ) (ε : ℝ) (y : ℝ) : ℝ := prim φ (y / ε)
noncomputable def fe'' (φ : ℝ → ℝ) (ε : ℝ) (y : ℝ) : ℝ := φ (y / ε) / ε

lemma Profile.hasDerivAt_fe (h : Profile φ b) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    HasDerivAt (fe φ ε) (fe' φ ε y) y := by
  have h1 : HasDerivAt (fun y : ℝ => y / ε) (1 / ε) y := (hasDerivAt_id y).div_const ε
  have h2 : HasDerivAt (prim (prim φ)) (prim φ (y / ε)) (y / ε) :=
    (h.continuous_prim.integral_hasStrictDerivAt 0 (y / ε)).hasDerivAt
  have := (h2.comp y h1).const_mul ε
  refine this.congr_deriv ?_
  unfold fe'; field_simp

lemma Profile.hasDerivAt_fe' (h : Profile φ b) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    HasDerivAt (fe' φ ε) (fe'' φ ε y) y := by
  have h1 : HasDerivAt (fun y : ℝ => y / ε) (1 / ε) y := (hasDerivAt_id y).div_const ε
  have := (h.hasDerivAt_prim (y / ε)).comp y h1
  refine this.congr_deriv ?_
  unfold fe''; ring

lemma Profile.continuous_fe'' (h : Profile φ b) (ε : ℝ) : Continuous (fe'' φ ε) := by
  unfold fe''; exact (h.cont.comp (continuous_id.div_const ε)).div_const ε

lemma Profile.continuous_fe' (h : Profile φ b) (ε : ℝ) : Continuous (fe' φ ε) := by
  unfold fe'; exact h.continuous_prim.comp (continuous_id.div_const ε)

lemma Profile.continuous_fe (h : Profile φ b) (ε : ℝ) : Continuous (fe φ ε) := by
  unfold fe
  exact continuous_const.mul
    ((continuous_prim_of h.continuous_prim).comp (continuous_id.div_const ε))

lemma Profile.fe_approx (h : Profile φ b) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    abs (fe φ ε y - kh φ b * |y|) ≤ ε * (2 * kh φ b * b) := by
  have := h.prim2_approx (y / ε)
  have e : fe φ ε y - kh φ b * |y| = ε * (prim (prim φ) (y / ε) - kh φ b * |y / ε|) := by
    unfold fe; rw [abs_div, abs_of_pos hε]; field_simp
  rw [e, abs_mul, abs_of_pos hε]
  exact mul_le_mul_of_nonneg_left this hε.le

lemma Profile.abs_fe'_le (h : Profile φ b) (ε y : ℝ) : |fe' φ ε y| ≤ kh φ b :=
  h.abs_prim_le _

lemma Profile.tendsto_fe' (h : Profile φ b) {ε : ℕ → ℝ} (hpos : ∀ j, 0 < ε j)
    (hε : Tendsto ε atTop (𝓝 0)) (y : ℝ) :
    Tendsto (fun j => fe' φ (ε j) y) atTop (𝓝 (kh φ b * Real.sign y)) := by
  rcases eq_or_ne y 0 with hy | hy
  · subst hy; simp [fe', prim_zero]
  · apply tendsto_const_nhds.congr'
    have hpos' : 0 < |y| / b := div_pos (abs_pos.2 hy) h.bpos
    filter_upwards [hε.eventually (gt_mem_nhds hpos')] with j hj
    unfold fe'
    have hb : b ≤ |y / ε j| := by
      rw [abs_div, abs_of_pos (hpos j), le_div_iff₀ (hpos j)]
      rw [lt_div_iff₀ h.bpos] at hj; linarith
    rw [h.prim_eq_sign hb]
    congr 1
    rcases lt_or_gt_of_ne hy with hy' | hy'
    · rw [Real.sign_of_neg hy', Real.sign_of_neg (div_neg_of_neg_of_pos hy' (hpos j))]
    · rw [Real.sign_of_pos hy', Real.sign_of_pos (div_pos hy' (hpos j))]

noncomputable def tr (a b : ℝ) (y : ℝ) : ℝ := max 0 (min 1 ((b - |y|) / (b - a)))

lemma tr_profile {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : Profile (tr a b) b where
  cont := continuous_const.max (continuous_const.min
    ((continuous_const.sub continuous_abs).div_const _))
  nonneg _ := le_max_left _ _
  even y := by simp [tr]
  supp y hy := by
    unfold tr
    have : (b - |y|) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    exact max_eq_left ((min_le_right _ _).trans this)
  bpos := lt_of_le_of_lt ha hab
  le_one y := max_le zero_le_one (min_le_left _ _)

lemma tr_le_one (a b y : ℝ) : tr a b y ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma tr_eq_one {a b y : ℝ} (hab : a < b) (hy : |y| ≤ a) : tr a b y = 1 := by
  unfold tr
  have : 1 ≤ (b - |y|) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

lemma tr_kh_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : a ≤ kh (tr a b) b := by
  have hP := tr_profile ha hab
  have h1 : prim (tr a b) a = a := by
    unfold prim
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (fun u hu => by
      rw [Set.uIcc_of_le ha] at hu
      exact tr_eq_one hab (by rw [abs_of_nonneg hu.1]; exact hu.2))]
    simp
  have := hP.prim_mono hab.le
  unfold kh; linarith

lemma tr_kh_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : kh (tr a b) b ≤ b := by
  have hP := tr_profile ha hab
  have := intervalIntegral.integral_mono_on (a := 0) (b := b) (f := tr a b) (g := fun _ => (1:ℝ)) (μ := MeasureTheory.volume)
    hP.bpos.le (hP.cont.intervalIntegrable 0 b) (continuous_const.intervalIntegrable 0 b)
    (fun x _ => tr_le_one a b x)
  simpa [kh, prim] using this

lemma tr_lower_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (y : ℝ) :
    tr (1 - δ) 1 y ≤ if -1 < y ∧ y < 1 then 1 else 0 := by
  split_ifs with h
  · exact tr_le_one _ _ _
  · have : 1 ≤ |y| := by
      rw [not_and_or] at h; rcases h with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    exact le_of_eq ((tr_profile (by linarith) (by linarith)).supp y this)

lemma tr_upper_ge {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    (if -1 < y ∧ y < 1 then (1 : ℝ) else 0) ≤ tr 1 (1 + δ) y := by
  split_ifs with h
  · exact le_of_eq (tr_eq_one (by linarith) (by rw [abs_le]; exact ⟨h.1.le, h.2.le⟩)).symm
  · exact (tr_profile zero_le_one (by linarith)).nonneg y

lemma Profile.fe''_nonneg (h : Profile φ b) {ε : ℝ} (hε : 0 < ε) (y : ℝ) : 0 ≤ fe'' φ ε y :=
  div_nonneg (h.nonneg _) hε.le

lemma Profile.abs_fe''_le (h : Profile φ b) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    |fe'' φ ε y| ≤ 1 / ε := by
  rw [abs_of_nonneg (h.fe''_nonneg hε y)]
  exact div_le_div_of_nonneg_right (h.le_one _) hε.le

lemma measurable_sign' : Measurable Real.sign := by
  have : Real.sign = fun y => if y < 0 then (-1 : ℝ) else if 0 < y then 1 else 0 := by
    funext y; rfl
  rw [this]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma abs_sign_le (y : ℝ) : |Real.sign y| ≤ 1 := by
  rcases lt_trichotomy y 0 with h | h | h
  · simp [Real.sign_of_neg h]
  · simp [h]
  · simp [Real.sign_of_pos h]

noncomputable def strip (ε y : ℝ) : ℝ := if -ε < y ∧ y < ε then 1 else 0

lemma measurable_strip (ε : ℝ) : Measurable (strip ε) :=
  Measurable.ite measurableSet_Ioo measurable_const measurable_const

lemma abs_strip_le (ε y : ℝ) : |strip ε y| ≤ 1 := by
  unfold strip; split_ifs <;> simp

lemma strip_nonneg (ε y : ℝ) : 0 ≤ strip ε y := by
  unfold strip; split_ifs <;> norm_num

lemma strip_scale {ε : ℝ} (hε : 0 < ε) (y : ℝ) : strip ε y = strip 1 (y / ε) := by
  simp only [strip, lt_div_iff₀ hε, div_lt_iff₀ hε, neg_mul, one_mul]

noncomputable def z0 (y : ℝ) : ℝ := if y = 0 then 1 else 0

lemma measurable_z0 : Measurable z0 :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const

lemma abs_z0_le (y : ℝ) : |z0 y| ≤ 1 := by
  unfold z0; split_ifs <;> simp

lemma z0_le_strip {ε : ℝ} (hε : 0 < ε) (y : ℝ) : z0 y ≤ strip ε y := by
  unfold z0 strip
  split_ifs with h1 h2 <;> try norm_num
  exact absurd ⟨by rw [h1]; linarith, by rw [h1]; linarith⟩ h2

noncomputable def clampF (n : ℕ) (y : ℝ) : ℝ := max (-1) (min 1 ((n : ℝ) * y))

lemma continuous_clampF (n : ℕ) : Continuous (clampF n) :=
  continuous_const.max (continuous_const.min (continuous_const.mul continuous_id))

lemma abs_clampF_le (n : ℕ) (y : ℝ) : |clampF n y| ≤ 1 := by
  unfold clampF; rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma tendsto_clampF (y : ℝ) : Tendsto (fun n => clampF n y) atTop (𝓝 (Real.sign y)) := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · rw [Real.sign_of_neg hy]
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (-y))
    have hN' := (div_lt_iff₀ (neg_pos.2 hy)).1 hN
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have : (n : ℝ) * y ≤ -1 := by nlinarith
    unfold clampF; rw [min_eq_right (by linarith), max_eq_left this]
  · subst hy; simp [clampF]
  · rw [Real.sign_of_pos hy]
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / y)
    have hN' := (div_lt_iff₀ hy).1 hN
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have : 1 ≤ (n : ℝ) * y := by nlinarith
    unfold clampF; rw [min_eq_left this, max_eq_right (by norm_num)]

section Prob

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {Y M : ℝ≥0 → Ω → ℝ} {Q W₁ W₂ : IncreasingClock Ω}

structure Hyp (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (Y M : ℝ≥0 → Ω → ℝ)
    (Q W₁ W₂ : IncreasingClock Ω) : Prop where
  hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N
  Yc : ∀ ω, Continuous (fun t => Y t ω)
  Ya : Adapted ℱ Y
  MQ : HasBracket P ℱ M Q
  W₁a : Adapted ℱ W₁.value
  W₂a : Adapted ℱ W₂.value
  dec : ∀ᵐ ω ∂P, ∀ t, Y t ω = Y 0 ω + M t ω + W₁.value t ω - W₂.value t ω

lemma meas_path (hYc : ∀ ω, Continuous (fun t => Y t ω)) (ω : Ω) {g : ℝ → ℝ}
    (hg : Measurable g) : Measurable (fun s : ℝ => g (Y s.toNNReal ω)) :=
  hg.comp ((hYc ω).comp continuous_real_toNNReal).measurable

lemma ci_int (hYc : ∀ ω, Continuous (fun t => Y t ω)) (K : IncreasingClock Ω) (ω : Ω)
    {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ => g (Y s.toNNReal ω)) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure :=
  integrableOn_of_bound (H := fun s w => g (Y s w)) (B := fun _ _ => C) (meas_path hYc ω hg)
    continuous_const (fun _ => hC _) t

lemma ci_cont (hYc : ∀ ω, Continuous (fun t => Y t ω)) (K : IncreasingClock Ω) (ω : Ω)
    {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) :
    Continuous (fun t => clockIntegral K (fun s w => g (Y s w)) t ω) :=
  continuous_clockIntegral (ci_int hYc K ω hg hC)

lemma ci_prog (hYc : ∀ ω, Continuous (fun t => Y t ω)) (hYa : Adapted ℱ Y) {g : ℝ → ℝ}
    (hg : Measurable g) : IsProgressive ℱ (fun s w => g (Y s w)) :=
  isProgressive_comp hYc hYa (g := fun _ y => g y) (hg.comp measurable_snd)

lemma ci_adapted (hYc : ∀ ω, Continuous (fun t => Y t ω)) (hYa : Adapted ℱ Y)
    {K : IncreasingClock Ω} (hK : Adapted ℱ K.value) {g : ℝ → ℝ} (hg : Measurable g) :
    Adapted ℱ (clockIntegral K (fun s w => g (Y s w))) :=
  adapted_clockIntegral hK (ci_prog hYc hYa hg)

lemma ci_meas (hYc : ∀ ω, Continuous (fun t => Y t ω)) (hYa : Adapted ℱ Y)
    {K : IncreasingClock Ω} (hK : Adapted ℱ K.value) {g : ℝ → ℝ} (hg : Measurable g)
    (t : ℝ≥0) : Measurable (clockIntegral K (fun s w => g (Y s w)) t) :=
  (ci_adapted hYc hYa hK hg t).mono (ℱ.le t) le_rfl

lemma ci_zero (K : IncreasingClock Ω) (H : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    clockIntegral K H 0 ω = 0 := by
  simp [clockIntegral]

lemma ci_nonneg (K : IncreasingClock Ω) {g : ℝ → ℝ} (hpos : ∀ y, 0 ≤ g y) (t : ℝ≥0) (ω : Ω) :
    0 ≤ clockIntegral K (fun s w => g (Y s w)) t ω :=
  setIntegral_nonneg measurableSet_Ioc (fun _ _ => hpos _)

lemma ci_mono_time (hYc : ∀ ω, Continuous (fun t => Y t ω)) (K : IncreasingClock Ω) (ω : Ω)
    {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) (hpos : ∀ y, 0 ≤ g y)
    {s t : ℝ≥0} (hst : s ≤ t) :
    clockIntegral K (fun s w => g (Y s w)) s ω ≤ clockIntegral K (fun s w => g (Y s w)) t ω := by
  unfold clockIntegral
  exact setIntegral_mono_set (ci_int hYc K ω hg hC t) (Eventually.of_forall fun _ => hpos _)
    (Set.Ioc_subset_Ioc_right (by exact_mod_cast hst)).eventuallyLE

lemma ci_mono_fun (hYc : ∀ ω, Continuous (fun t => Y t ω)) (K : IncreasingClock Ω) (ω : Ω)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) {C D : ℝ} (hC : ∀ y, |f y| ≤ C)
    (hD : ∀ y, |g y| ≤ D) (hfg : ∀ y, f y ≤ g y) (t : ℝ≥0) :
    clockIntegral K (fun s w => f (Y s w)) t ω ≤ clockIntegral K (fun s w => g (Y s w)) t ω :=
  setIntegral_mono (ci_int hYc K ω hf hC t) (ci_int hYc K ω hg hD t) (fun _ => hfg _)

variable [IsProbabilityMeasure P] [P.IsComplete]

open EthierKurtz.ItoAux in
lemma exists_Zs (h : Hyp P ℱ Y M Q W₁ W₂) :
    ∃ Zs : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => Zs t ω)) ∧
      IsStochInt P ℱ M Q (fun s ω => Real.sign (Y s ω)) Zs := by
  have hJ : ∀ n : ℕ, ∃ J : ℝ≥0 → Ω → ℝ,
      IsStochInt P ℱ M Q (fun s ω => clampF n (Y s ω)) J := fun n => by
    obtain ⟨J, -, hJ, -⟩ := exists_isStochInt_cont h.hcomplete h.MQ
      (H := fun s ω => clampF n (Y s ω)) (fun ω => (continuous_clampF n).comp (h.Yc ω))
      (fun t => (continuous_clampF n).measurable.comp (h.Ya t))
    exact ⟨J, hJ⟩
  choose J hJ using hJ
  obtain ⟨Zs, hc, hs, -⟩ := isStochInt_limit h.hcomplete h.MQ
    (H := fun n s ω => clampF n (Y s ω)) (K := fun _ _ => 1) (fun _ => continuous_const)
    (fun _ => measurable_const) (fun n t ω => abs_clampF_le n _) (fun t ω => tendsto_clampF _) hJ
  exact ⟨Zs, hc, hs⟩

noncomputable def ell (Y Zs : ℝ≥0 → Ω → ℝ) (W₁ W₂ : IncreasingClock Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  |Y t ω| - |Y 0 ω| - Zs t ω - (clockIntegral W₁ (fun s w => Real.sign (Y s w)) t ω -
    clockIntegral W₂ (fun s w => Real.sign (Y s w)) t ω)

noncomputable def occ (Q : IncreasingClock Ω) (Y : ℝ≥0 → Ω → ℝ) (φ : ℝ → ℝ) (ε : ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * clockIntegral Q (fun s w => fe'' φ ε (Y s w)) t ω

lemma ell_cont (h : Hyp P ℱ Y M Q W₁ W₂) {Zs : ℝ≥0 → Ω → ℝ}
    (hZsc : ∀ ω, Continuous (fun t => Zs t ω)) (ω : Ω) :
    Continuous (fun t => ell Y Zs W₁ W₂ t ω) := by
  unfold ell
  exact (((continuous_abs.comp (h.Yc ω)).sub continuous_const).sub (hZsc ω)).sub
    ((ci_cont h.Yc W₁ ω measurable_sign' abs_sign_le).sub
      (ci_cont h.Yc W₂ ω measurable_sign' abs_sign_le))

lemma ell_adapted (h : Hyp P ℱ Y M Q W₁ W₂) {Zs : ℝ≥0 → Ω → ℝ}
    (hZs : IsStochInt P ℱ M Q (fun s ω => Real.sign (Y s ω)) Zs) :
    Adapted ℱ (ell Y Zs W₁ W₂) := by
  intro t
  have h1 : Measurable[ℱ t] (fun ω => |Y t ω|) := continuous_abs.measurable.comp (h.Ya t)
  have h2 : Measurable[ℱ t] (fun ω => |Y 0 ω|) :=
    continuous_abs.measurable.comp ((h.Ya 0).mono (ℱ.mono bot_le) le_rfl)
  have h3 : Measurable[ℱ t] (Zs t) := hZs.1.2.2.2.2.1.1 t
  have h4 := ci_adapted h.Yc h.Ya h.W₁a measurable_sign' t
  have h5 := ci_adapted h.Yc h.Ya h.W₂a measurable_sign' t
  exact ((h1.sub h2).sub h3).sub (h4.sub h5)

lemma ell_meas (h : Hyp P ℱ Y M Q W₁ W₂) {Zs : ℝ≥0 → Ω → ℝ}
    (hZs : IsStochInt P ℱ M Q (fun s ω => Real.sign (Y s ω)) Zs) (t : ℝ≥0) :
    Measurable (ell Y Zs W₁ W₂ t) :=
  (ell_adapted h hZs t).mono (ℱ.le t) le_rfl

lemma ell_zero (h : Hyp P ℱ Y M Q W₁ W₂) {Zs : ℝ≥0 → Ω → ℝ}
    (hZs : IsStochInt P ℱ M Q (fun s ω => Real.sign (Y s ω)) Zs) :
    ∀ᵐ ω ∂P, ell Y Zs W₁ W₂ 0 ω = 0 := by
  filter_upwards [hZs.1.2.2.2.2.1.2.2.1] with ω hω
  simp [ell, hω, ci_zero]

lemma isFiniteMeasure_restrict_clock (K : IncreasingClock Ω) (ω : Ω) (t : ℝ≥0) :
    IsFiniteMeasure (((K.path ω).measure).restrict (Set.Ioc 0 (t : ℝ))) :=
  ⟨by rw [Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_lt_top⟩

open EthierKurtz.ItoAux in
lemma occ_tendsto (h : Hyp P ℱ Y M Q W₁ W₂) {Zs : ℝ≥0 → Ω → ℝ}
    (hZs : IsStochInt P ℱ M Q (fun s ω => Real.sign (Y s ω)) Zs) {φ : ℝ → ℝ} {b : ℝ}
    (hφ : Profile φ b) {ε : ℕ → ℝ} (hpos : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0))
    (t : ℝ≥0) :
    TendstoInMeasure P (fun j => occ Q Y φ (ε j) t) atTop
      (fun ω => kh φ b * ell Y Zs W₁ W₂ t ω) := by
  have hito : ∀ j, ∃ J : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => J t ω)) ∧
      IsStochInt P ℱ M Q (fun s ω => fe' φ (ε j) (Y s ω)) J ∧
      ∀ᵐ ω ∂P, ∀ t, fe φ (ε j) (Y t ω) = fe φ (ε j) (Y 0 ω) + J t ω +
        (clockIntegral W₁ (fun s w => fe' φ (ε j) (Y s w)) t ω -
          clockIntegral W₂ (fun s w => fe' φ (ε j) (Y s w)) t ω) +
        (1 / 2 : ℝ) * clockIntegral Q (fun s w => fe'' φ (ε j) (Y s w)) t ω := fun j =>
    ito_time_indep h.hcomplete h.Yc h.Ya h.MQ h.W₁a h.W₂a h.dec (hφ.hasDerivAt_fe (hpos j))
      (hφ.hasDerivAt_fe' (hpos j)) (hφ.continuous_fe'' _)
  choose J _hJc hJ hJid using hito
  obtain ⟨J', -, hJ', hJlim⟩ := isStochInt_limit h.hcomplete h.MQ
    (H := fun j s ω => fe' φ (ε j) (Y s ω)) (H' := fun s ω => kh φ b * Real.sign (Y s ω))
    (K := fun _ _ => kh φ b) (fun _ => continuous_const) (fun _ => measurable_const)
    (fun j s ω => hφ.abs_fe'_le _ _) (fun s ω => hφ.tendsto_fe' hpos hε _) hJ
  have hB : LocBddBy ℱ (fun s ω => Real.sign (Y s ω)) (fun _ _ => 1) :=
    ⟨fun _ => continuous_const, fun _ => measurable_const, fun _ _ => abs_sign_le _⟩
  have hlin := isStochInt_linear h.hcomplete hZs hZs hB hB (kh φ b) 0
  simp only [zero_mul, add_zero] at hlin
  have huniq := isStochInt_unique h.hcomplete hlin hJ'.1
  have hJt : TendstoInMeasure P (fun j => J j t) atTop (fun ω => kh φ b * Zs t ω) :=
    (hJlim t).congr_right (by filter_upwards [huniq] with ω hω; exact hω t)
  have hF : ∀ u : ℝ≥0, TendstoInMeasure P (fun j ω => fe φ (ε j) (Y u ω)) atTop
      (fun ω => kh φ b * |Y u ω|) := by
    intro u
    refine tendstoInMeasure_of_tendsto_ae (fun j => ?_) (Eventually.of_forall fun ω => ?_)
    · exact ((hφ.continuous_fe _).measurable.comp
        ((h.Ya u).mono (ℱ.le u) le_rfl)).aestronglyMeasurable
    · have hC : Tendsto (fun j => ε j * (2 * kh φ b * b)) atTop (𝓝 0) := by
        simpa using hε.mul_const (2 * kh φ b * b)
      refine tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (fun j => dist_nonneg) (fun j => ?_) hC)
      rw [Real.dist_eq]; exact hφ.fe_approx (hpos j) _
  have hW : ∀ W : IncreasingClock Ω, Adapted ℱ W.value →
      TendstoInMeasure P (fun j => clockIntegral W (fun s w => fe' φ (ε j) (Y s w)) t) atTop
        (fun ω => kh φ b * clockIntegral W (fun s w => Real.sign (Y s w)) t ω) := by
    intro W hWa
    refine tendstoInMeasure_of_tendsto_ae (fun j => (ci_meas h.Yc h.Ya hWa
      (hφ.continuous_fe' _).measurable t).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
    have := isFiniteMeasure_restrict_clock W ω t
    unfold clockIntegral
    rw [← integral_const_mul]
    refine tendsto_integral_of_dominated_convergence (fun _ => kh φ b) (fun j => ?_)
      (integrable_const _) (fun j => Eventually.of_forall fun s => ?_)
      (Eventually.of_forall fun s => hφ.tendsto_fe' hpos hε _)
    · exact (meas_path h.Yc ω (hφ.continuous_fe' _).measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hφ.abs_fe'_le _ _
  have hcomb := tim_sub (tim_sub (tim_sub (hF t) (hF 0)) hJt) (tim_sub (hW W₁ h.W₁a) (hW W₂ h.W₂a))
  refine (hcomb.congr_left (fun j => ?_)).congr_right ?_
  · filter_upwards [hJid j] with ω hω
    have := hω t
    unfold occ; linarith
  · exact Eventually.of_forall fun ω => by simp only [ell]; ring

omit [IsProbabilityMeasure P] [P.IsComplete] in
lemma occ_mono (h : Hyp P ℱ Y M Q W₁ W₂) {φ : ℝ → ℝ} {b : ℝ} (hφ : Profile φ b) {ε : ℝ}
    (hε : 0 < ε) (ω : Ω) {s t : ℝ≥0} (hst : s ≤ t) : occ Q Y φ ε s ω ≤ occ Q Y φ ε t ω := by
  unfold occ
  exact mul_le_mul_of_nonneg_left (ci_mono_time h.Yc Q ω (hφ.continuous_fe'' ε).measurable
    (hφ.abs_fe''_le hε) (hφ.fe''_nonneg hε) hst) (by norm_num)

open EthierKurtz.ItoAux in
lemma ell_mono_pair (h : Hyp P ℱ Y M Q W₁ W₂) {Zs : ℝ≥0 → Ω → ℝ}
    (hZs : IsStochInt P ℱ M Q (fun s ω => Real.sign (Y s ω)) Zs) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, ell Y Zs W₁ W₂ s ω ≤ ell Y Zs W₁ W₂ t ω := by
  have hφ := tr_profile (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
  have hk : (1 / 2 : ℝ) ≤ kh (tr (1 / 2) 1) 1 := tr_kh_ge (by norm_num) (by norm_num)
  have hpos : ∀ j : ℕ, 0 < 1 / ((j : ℝ) + 1) := fun j => by positivity
  have hε : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := tim_sub (occ_tendsto h hZs hφ hpos hε t) (occ_tendsto h hZs hφ hpos hε s)
  have h2 := tim_nonneg h1 (fun j ω => sub_nonneg.2 (occ_mono h hφ (hpos j) ω hst))
  filter_upwards [h2] with ω hω
  have : kh (tr (1 / 2) 1) 1 * ell Y Zs W₁ W₂ s ω ≤ kh (tr (1 / 2) 1) 1 * ell Y Zs W₁ W₂ t ω := by
    linarith
  exact le_of_mul_le_mul_left this (by linarith)

lemma ell_good (h : Hyp P ℱ Y M Q W₁ W₂) {Zs : ℝ≥0 → Ω → ℝ}
    (hZsc : ∀ ω, Continuous (fun t => Zs t ω))
    (hZs : IsStochInt P ℱ M Q (fun s ω => Real.sign (Y s ω)) Zs) :
    ∀ᵐ ω ∂P, Monotone (fun t => ell Y Zs W₁ W₂ t ω) ∧ ell Y Zs W₁ W₂ 0 ω = 0 := by
  have hall : ∀ᵐ ω ∂P, ∀ abc : ℕ × ℕ × ℕ, abc.1 ≤ abc.2.1 →
      ell Y Zs W₁ W₂ ((abc.1 : ℝ≥0) / (abc.2.2 + 1)) ω ≤
        ell Y Zs W₁ W₂ ((abc.2.1 : ℝ≥0) / (abc.2.2 + 1)) ω := by
    rw [ae_all_iff]; intro abc
    by_cases hab : abc.1 ≤ abc.2.1
    · have hle : ((abc.1 : ℝ≥0) / (abc.2.2 + 1)) ≤ ((abc.2.1 : ℝ≥0) / (abc.2.2 + 1)) := by
        gcongr
      filter_upwards [ell_mono_pair h hZs hle] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h' => absurd h' hab
  filter_upwards [hall, ell_zero h hZs] with ω hω h0
  exact ⟨EthierKurtz.ItoAux.monotone_of_rat (ell_cont h hZsc ω)
    (fun a b c hab => hω (a, b, c) hab), h0⟩

lemma exists_clock (h : Hyp P ℱ Y M Q W₁ W₂) {Zs : ℝ≥0 → Ω → ℝ}
    (hZsc : ∀ ω, Continuous (fun t => Zs t ω))
    (hZs : IsStochInt P ℱ M Q (fun s ω => Real.sign (Y s ω)) Zs) :
    ∃ ℓ : IncreasingClock Ω, Adapted ℱ ℓ.value ∧
      ∀ᵐ ω ∂P, ∀ t, ℓ.value t ω = ell Y Zs W₁ W₂ t ω := by
  set bad := {ω | ¬ (Monotone (fun t => ell Y Zs W₁ W₂ t ω) ∧ ell Y Zs W₁ W₂ 0 ω = 0)}
  have hbad : P bad = 0 := ae_iff.1 (ell_good h hZsc hZs)
  set G := (toMeasurable P bad)ᶜ
  have hGgood : ∀ ω ∈ G, Monotone (fun t => ell Y Zs W₁ W₂ t ω) ∧ ell Y Zs W₁ W₂ 0 ω = 0 := by
    intro ω hω
    by_contra hc
    exact hω (subset_toMeasurable P bad hc)
  have hG0 : MeasurableSet[ℱ 0] G :=
    (h.hcomplete _ (measurableSet_toMeasurable P bad) (by rw [measure_toMeasurable]; exact hbad)).compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff]
    simp only [G, Set.mem_compl_iff, not_not, Set.setOf_mem_eq, measure_toMeasurable]
    exact hbad
  classical
  refine ⟨clockOf (fun t ω => G.indicator (ell Y Zs W₁ W₂ t) ω) (fun ω => ?_) (fun ω => ?_)
    (fun ω => ?_), ?_, ?_⟩
  · by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]; exact ell_cont h hZsc ω
    · simp only [Set.indicator_of_notMem hω]; exact continuous_const
  · by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]; exact (hGgood ω hω).1
    · simp only [Set.indicator_of_notMem hω]; exact fun _ _ _ => le_rfl
  · by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]; exact (hGgood ω hω).2
    · simp only [Set.indicator_of_notMem hω]
  · intro t
    have := (ell_adapted h hZs t).indicator ((ℱ.mono bot_le) _ hG0)
    convert this using 1
    funext ω; exact clockOf_value _ _ _ _ t ω
  · filter_upwards [hGae] with ω hω t
    simp only [clockOf_value, Set.indicator_of_mem hω]

omit [IsProbabilityMeasure P] [P.IsComplete] in
lemma occ_le_strip (h : Hyp P ℱ Y M Q W₁ W₂) {φ : ℝ → ℝ} {b : ℝ} (hφ : Profile φ b)
    (hle : ∀ z, φ z ≤ strip 1 z) {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) (ω : Ω) :
    occ Q Y φ ε t ω ≤ (2 * ε)⁻¹ * clockIntegral Q (fun s w => strip ε (Y s w)) t ω := by
  have e1 : occ Q Y φ ε t ω = clockIntegral Q (fun s w => (2 * ε)⁻¹ * φ (Y s w / ε)) t ω := by
    unfold occ clockIntegral fe''
    rw [← integral_const_mul]
    congr 1; funext s; field_simp
  have e2 : (2 * ε)⁻¹ * clockIntegral Q (fun s w => strip ε (Y s w)) t ω =
      clockIntegral Q (fun s w => (2 * ε)⁻¹ * strip ε (Y s w)) t ω := by
    unfold clockIntegral; rw [← integral_const_mul]
  rw [e1, e2]
  refine ci_mono_fun (f := fun y => (2 * ε)⁻¹ * φ (y / ε)) (g := fun y => (2 * ε)⁻¹ * strip ε y)
    h.Yc Q ω ((hφ.cont.comp (continuous_id.div_const ε)).measurable.const_mul _)
    ((measurable_strip ε).const_mul _) (C := (2 * ε)⁻¹) (D := (2 * ε)⁻¹) (fun y => ?_) (fun y => ?_)
    (fun y => ?_) t
  · rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (by rw [abs_of_nonneg (hφ.nonneg _)]; exact hφ.le_one _)
  · rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_strip_le _ _)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [strip_scale hε]; exact hle _

omit [IsProbabilityMeasure P] [P.IsComplete] in
lemma strip_le_occ (h : Hyp P ℱ Y M Q W₁ W₂) {φ : ℝ → ℝ} {b : ℝ} (hφ : Profile φ b)
    (hle : ∀ z, strip 1 z ≤ φ z) {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) (ω : Ω) :
    (2 * ε)⁻¹ * clockIntegral Q (fun s w => strip ε (Y s w)) t ω ≤ occ Q Y φ ε t ω := by
  have e1 : occ Q Y φ ε t ω = clockIntegral Q (fun s w => (2 * ε)⁻¹ * φ (Y s w / ε)) t ω := by
    unfold occ clockIntegral fe''
    rw [← integral_const_mul]
    congr 1; funext s; field_simp
  have e2 : (2 * ε)⁻¹ * clockIntegral Q (fun s w => strip ε (Y s w)) t ω =
      clockIntegral Q (fun s w => (2 * ε)⁻¹ * strip ε (Y s w)) t ω := by
    unfold clockIntegral; rw [← integral_const_mul]
  rw [e1, e2]
  refine ci_mono_fun (g := fun y => (2 * ε)⁻¹ * φ (y / ε)) (f := fun y => (2 * ε)⁻¹ * strip ε y)
    h.Yc Q ω ((measurable_strip ε).const_mul _)
    ((hφ.cont.comp (continuous_id.div_const ε)).measurable.const_mul _)
    (C := (2 * ε)⁻¹) (D := (2 * ε)⁻¹) (fun y => ?_) (fun y => ?_) (fun y => ?_) t
  · rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_strip_le _ _)
  · rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (by rw [abs_of_nonneg (hφ.nonneg _)]; exact hφ.le_one _)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [strip_scale hε]; exact hle _

lemma strip_tendsto_seq (h : Hyp P ℱ Y M Q W₁ W₂) {Zs : ℝ≥0 → Ω → ℝ}
    (hZs : IsStochInt P ℱ M Q (fun s ω => Real.sign (Y s ω)) Zs) {ε : ℕ → ℝ}
    (hpos : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0)) (t : ℝ≥0) :
    TendstoInMeasure P (fun j ω => (2 * ε j)⁻¹ *
      clockIntegral Q (fun s w => strip (ε j) (Y s w)) t ω) atTop (ell Y Zs W₁ W₂ t) := by
  rw [tendstoInMeasure_iff_dist]
  intro η hη
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  have he2 : 0 < e / 2 := ENNReal.half_pos he.ne'
  have he4 : 0 < e / 2 / 2 := ENNReal.half_pos he2.ne'

  have hNlim : Tendsto (fun N : ℕ => P {ω | (N : ℝ) ≤ |ell Y Zs W₁ W₂ t ω|}) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := P)
      (s := fun N : ℕ => {ω | (N : ℝ) ≤ |ell Y Zs W₁ W₂ t ω|})
      (fun N => (measurableSet_le measurable_const (ell_meas h hZs t).abs).nullMeasurableSet)
      (fun N₁ N₂ hN ω (hω : (N₂ : ℝ) ≤ _) => (show (N₁ : ℝ) ≤ _ from le_trans (Nat.cast_le.2 hN) hω)) ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ N : ℕ, {ω | (N : ℝ) ≤ |ell Y Zs W₁ W₂ t ω|}) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_le]
      exact exists_nat_gt _
    rw [hempty, measure_empty] at this
    exact this
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.1 hNlim (e / 2) he2).exists
  set δ : ℝ := min (1 / 2) (η / (2 * ((N : ℝ) + 1)))
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδN : δ * N ≤ η / 2 := by
    have h1 : δ ≤ η / (2 * ((N : ℝ) + 1)) := min_le_right _ _
    have h2 : η / (2 * ((N : ℝ) + 1)) * N ≤ η / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact (mul_le_mul_of_nonneg_right h1 hN0).trans h2
  have hL := tr_profile (a := 1 - δ) (b := 1) (by linarith) (by linarith)
  have hU := tr_profile (a := 1) (b := 1 + δ) (by norm_num) (by linarith)
  have hkL1 : 1 - δ ≤ kh (tr (1 - δ) 1) 1 := tr_kh_ge (by linarith) (by linarith)
  have hkL2 : kh (tr (1 - δ) 1) 1 ≤ 1 := tr_kh_le (by linarith) (by linarith)
  have hkU1 : 1 ≤ kh (tr 1 (1 + δ)) (1 + δ) := tr_kh_ge (by norm_num) (by linarith)
  have hkU2 : kh (tr 1 (1 + δ)) (1 + δ) ≤ 1 + δ := tr_kh_le (by norm_num) (by linarith)
  have hLt := tendstoInMeasure_iff_dist.1 (occ_tendsto h hZs hL hpos hε t) (η / 2) (by linarith)
  have hUt := tendstoInMeasure_iff_dist.1 (occ_tendsto h hZs hU hpos hε t) (η / 2) (by linarith)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hLt _ he4, ENNReal.tendsto_nhds_zero.1 hUt _ he4]
    with j hjL hjU
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add hjU hjL)) hN).trans
      (le_of_eq (by rw [ENNReal.add_halves, ENNReal.add_halves]))))
  intro ω hω
  simp only [Set.mem_union, Set.mem_setOf_eq] at hω ⊢
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨⟨hu, hl⟩, hn⟩ := hcon
  rw [Real.dist_eq, abs_lt] at hu hl
  rw [Real.dist_eq] at hω
  have hA1 := occ_le_strip h hL (fun z => tr_lower_le hδ hδ1 z) (hpos j) t ω
  have hA2 := strip_le_occ h hU (fun z => tr_upper_ge hδ z) (hpos j) t ω
  set ℓ := ell Y Zs W₁ W₂ t ω
  set A := (2 * ε j)⁻¹ * clockIntegral Q (fun s w => strip (ε j) (Y s w)) t ω
  have e1 : (kh (tr 1 (1 + δ)) (1 + δ) - 1) * ℓ ≤ δ * N := by
    have := mul_le_mul_of_nonneg_left (le_abs_self ℓ) (by linarith : 0 ≤ kh (tr 1 (1 + δ)) (1 + δ) - 1)
    have := mul_le_mul (by linarith : kh (tr 1 (1 + δ)) (1 + δ) - 1 ≤ δ) hn.le (abs_nonneg ℓ) hδ.le
    linarith
  have e2 : (1 - kh (tr (1 - δ) 1) 1) * ℓ ≤ δ * N := by
    have := mul_le_mul_of_nonneg_left (le_abs_self ℓ) (by linarith : 0 ≤ 1 - kh (tr (1 - δ) 1) 1)
    have := mul_le_mul (by linarith : 1 - kh (tr (1 - δ) 1) 1 ≤ δ) hn.le (abs_nonneg ℓ) hδ.le
    linarith
  have := abs_lt.2 (⟨by nlinarith, by nlinarith⟩ : -η < A - ℓ ∧ A - ℓ < η)
  linarith

lemma tim_filter_of_seq {f : ℝ → Ω → ℝ} {g : Ω → ℝ}
    (hseq : ∀ u : ℕ → ℝ, (∀ j, 0 < u j) → Tendsto u atTop (𝓝 0) →
      TendstoInMeasure P (fun j => f (u j)) atTop g) :
    TendstoInMeasure P f (𝓝[>] (0 : ℝ)) g := by
  rw [tendstoInMeasure_iff_dist]
  intro η hη
  refine tendsto_of_seq_tendsto fun x hx => ?_
  rw [tendsto_nhdsWithin_iff] at hx
  obtain ⟨hx0, hxpos⟩ := hx
  classical
  set u : ℕ → ℝ := fun j => if 0 < x j then x j else 1 / ((j : ℝ) + 1)
  have hux : ∀ᶠ j in atTop, u j = x j := hxpos.mono fun j hj => if_pos hj
  have hupos : ∀ j, 0 < u j := fun j => by
    simp only [u]; split_ifs with hh
    · exact hh
    · positivity
  have hu0 : Tendsto u atTop (𝓝 0) := hx0.congr' (hux.mono fun j hj => hj.symm)
  have := tendstoInMeasure_iff_dist.1 (hseq u hupos hu0) η hη
  refine this.congr' (hux.mono fun j hj => ?_)
  simp only [Function.comp, hj]

lemma zero_occ (h : Hyp P ℱ Y M Q W₁ W₂) {Zs : ℝ≥0 → Ω → ℝ}
    (hZs : IsStochInt P ℱ M Q (fun s ω => Real.sign (Y s ω)) Zs) :
    ∀ᵐ ω ∂P, ∀ t, clockIntegral Q (fun s w => z0 (Y s w)) t ω = 0 := by
  have hpos : ∀ j : ℕ, 0 < 1 / ((j : ℝ) + 1) := fun j => by positivity
  have hε : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hn : ∀ n : ℕ, ∀ᵐ ω ∂P, clockIntegral Q (fun s w => z0 (Y s w)) (n : ℝ≥0) ω = 0 := by
    intro n
    obtain ⟨ns, hns, hlim⟩ := (strip_tendsto_seq h hZs hpos hε (n : ℝ≥0)).exists_seq_tendsto_ae
    filter_upwards [hlim] with ω hω
    have hkey : ∀ k, clockIntegral Q (fun s w => z0 (Y s w)) (n : ℝ≥0) ω ≤
        (2 * (1 / ((ns k : ℝ) + 1))) * ((2 * (1 / ((ns k : ℝ) + 1)))⁻¹ *
          clockIntegral Q (fun s w => strip (1 / ((ns k : ℝ) + 1)) (Y s w)) (n : ℝ≥0) ω) := by
      intro k
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      exact ci_mono_fun h.Yc Q ω measurable_z0 (measurable_strip _) abs_z0_le (abs_strip_le _)
        (z0_le_strip (hpos _)) _
    have htend : Tendsto (fun k => (2 * (1 / ((ns k : ℝ) + 1))) * ((2 * (1 / ((ns k : ℝ) + 1)))⁻¹ *
          clockIntegral Q (fun s w => strip (1 / ((ns k : ℝ) + 1)) (Y s w)) (n : ℝ≥0) ω))
        atTop (𝓝 (2 * 0 * ell Y Zs W₁ W₂ n ω)) :=
      ((hε.comp hns.tendsto_atTop).const_mul 2).mul hω
    rw [mul_zero, zero_mul] at htend
    exact le_antisymm (ge_of_tendsto' htend hkey) (ci_nonneg Q (fun y => by unfold z0; split_ifs <;> norm_num) _ ω)
  rw [← ae_all_iff] at hn
  filter_upwards [hn] with ω hω t
  refine le_antisymm ?_ (ci_nonneg Q (fun y => by unfold z0; split_ifs <;> norm_num) _ ω)
  calc clockIntegral Q (fun s w => z0 (Y s w)) t ω
      ≤ clockIntegral Q (fun s w => z0 (Y s w)) (⌈t⌉₊ : ℝ≥0) ω :=
        ci_mono_time h.Yc Q ω measurable_z0 abs_z0_le
          (fun y => by unfold z0; split_ifs <;> norm_num) (Nat.le_ceil t)
    _ = 0 := hω _

open EthierKurtz.ItoAux in
lemma ell_flat (h : Hyp P ℱ Y M Q W₁ W₂) {Zs : ℝ≥0 → Ω → ℝ}
    (hZs : IsStochInt P ℱ M Q (fun s ω => Real.sign (Y s ω)) Zs) {a b δ : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, (∀ s : ℝ, a ≤ s → s ≤ b → δ ≤ |Y s.toNNReal ω|) →
      ell Y Zs W₁ W₂ b.toNNReal ω = ell Y Zs W₁ W₂ a.toNNReal ω := by
  have hpos : ∀ j : ℕ, 0 < δ / ((j : ℝ) + 2) := fun j => by positivity
  have hlt : ∀ j : ℕ, δ / ((j : ℝ) + 2) < δ := fun j => by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hε : Tendsto (fun j : ℕ => δ / ((j : ℝ) + 2)) atTop (𝓝 0) := by
    have : Tendsto (fun j : ℕ => ((j : ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact this.const_div_atTop δ
  have hd := tim_sub (strip_tendsto_seq h hZs hpos hε b.toNNReal)
    (strip_tendsto_seq h hZs hpos hε a.toNNReal)
  obtain ⟨ns, -, hlim⟩ := hd.exists_seq_tendsto_ae
  filter_upwards [hlim] with ω hω hE
  have hzero : ∀ j : ℕ, (2 * (δ / ((j : ℝ) + 2)))⁻¹ *
      clockIntegral Q (fun s w => strip (δ / ((j : ℝ) + 2)) (Y s w)) b.toNNReal ω -
      (2 * (δ / ((j : ℝ) + 2)))⁻¹ *
      clockIntegral Q (fun s w => strip (δ / ((j : ℝ) + 2)) (Y s w)) a.toNNReal ω = 0 := by
    intro j
    rw [← mul_sub, sub_eq_zero_of_eq, mul_zero]
    unfold clockIntegral
    rw [Real.coe_toNNReal _ (ha.trans hab), Real.coe_toNNReal _ ha,
      ← Set.Ioc_union_Ioc_eq_Ioc ha hab,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (by have := ci_int h.Yc Q ω (measurable_strip (δ / ((j : ℝ) + 2))) (abs_strip_le _)
              a.toNNReal
            rwa [Real.coe_toNNReal _ ha] at this)
        (by have := ci_int h.Yc Q ω (measurable_strip (δ / ((j : ℝ) + 2))) (abs_strip_le _)
              b.toNNReal
            rw [Real.coe_toNNReal _ (ha.trans hab)] at this
            exact this.mono_set (Set.Ioc_subset_Ioc_left ha))]
    rw [setIntegral_eq_zero_of_forall_eq_zero (t := Set.Ioc a b), add_zero]
    intro s hs
    have h1 := hE s hs.1.le hs.2
    show strip _ _ = 0
    unfold strip
    rw [if_neg]
    rintro ⟨h2, h3⟩
    have := abs_lt.2 ⟨h2, h3⟩
    linarith [hlt j]
  have : Tendsto (fun i => (2 * (δ / ((ns i : ℝ) + 2)))⁻¹ *
      clockIntegral Q (fun s w => strip (δ / ((ns i : ℝ) + 2)) (Y s w)) b.toNNReal ω -
      (2 * (δ / ((ns i : ℝ) + 2)))⁻¹ *
      clockIntegral Q (fun s w => strip (δ / ((ns i : ℝ) + 2)) (Y s w)) a.toNNReal ω) atTop
      (𝓝 0) := by
    simp only [hzero]; exact tendsto_const_nhds
  have := tendsto_nhds_unique hω this
  linarith

omit [IsProbabilityMeasure P] [P.IsComplete] in
lemma clock_path_eq (ℓ : IncreasingClock Ω) (ω : Ω) {r : ℝ} (hr : 0 ≤ r) :
    ℓ.path ω r = ℓ.value r.toNNReal ω := by
  simp [IncreasingClock.value, Real.coe_toNNReal _ hr]

lemma support_null (h : Hyp P ℱ Y M Q W₁ W₂) {Zs : ℝ≥0 → Ω → ℝ}
    (hZs : IsStochInt P ℱ M Q (fun s ω => Real.sign (Y s ω)) Zs) {ℓ : IncreasingClock Ω}
    (hℓ : ∀ᵐ ω ∂P, ∀ t, ℓ.value t ω = ell Y Zs W₁ W₂ t ω) :
    ∀ᵐ ω ∂P, ∀ t, clockIntegral ℓ (fun s w => if Y s w = 0 then 0 else 1) t ω = 0 := by
  have hall : ∀ᵐ ω ∂P, ∀ q : ℚ × ℚ × ℚ, 0 ≤ (q.1 : ℝ) → (q.1 : ℝ) ≤ q.2.1 → 0 < (q.2.2 : ℝ) →
      (∀ s : ℝ, (q.1 : ℝ) ≤ s → s ≤ q.2.1 → (q.2.2 : ℝ) ≤ |Y s.toNNReal ω|) →
      ell Y Zs W₁ W₂ (q.2.1 : ℝ).toNNReal ω = ell Y Zs W₁ W₂ (q.1 : ℝ).toNNReal ω := by
    rw [ae_all_iff]; intro q
    by_cases hc : 0 ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ q.2.1 ∧ 0 < (q.2.2 : ℝ)
    · filter_upwards [ell_flat h hZs hc.1 hc.2.1 hc.2.2] with ω hω _ _ _ hE using hω hE
    · exact Eventually.of_forall fun ω h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
  filter_upwards [hall, hℓ] with ω hω hℓω
  intro t
  set μ := (ℓ.path ω).measure
  have hcont : Continuous (fun r : ℝ => |Y r.toNNReal ω|) :=
    continuous_abs.comp ((h.Yc ω).comp continuous_real_toNNReal)
  have key : μ {s : ℝ | 0 < s ∧ Y s.toNNReal ω ≠ 0} = 0 := by
    set S : ℚ × ℚ × ℚ → Set ℝ := fun q => {s | (0 ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ q.2.1 ∧
      0 < (q.2.2 : ℝ) ∧
      (∀ s : ℝ, (q.1 : ℝ) ≤ s → s ≤ q.2.1 → (q.2.2 : ℝ) ≤ |Y s.toNNReal ω|)) ∧
      s ∈ Set.Ioc (q.1 : ℝ) q.2.1}
    have hS : ∀ q, μ (S q) = 0 := by
      intro q
      by_cases hc : 0 ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ q.2.1 ∧ 0 < (q.2.2 : ℝ) ∧
          (∀ s : ℝ, (q.1 : ℝ) ≤ s → s ≤ q.2.1 → (q.2.2 : ℝ) ≤ |Y s.toNNReal ω|)
      · refine measure_mono_null (fun s hs => hs.2) ?_
        rw [StieltjesFunction.measure_Ioc, clock_path_eq ℓ ω (hc.1.trans hc.2.1),
          clock_path_eq ℓ ω hc.1, hℓω, hℓω, hω q hc.1 hc.2.1 hc.2.2.1 hc.2.2.2, sub_self,
          ENNReal.ofReal_zero]
      · exact measure_mono_null (fun s hs => (hc hs.1).elim) measure_empty
    refine measure_mono_null (fun s hs => ?_) (measure_iUnion_null hS)
    obtain ⟨hs0, hsY⟩ := hs
    have hv : 0 < |Y s.toNNReal ω| := abs_pos.2 hsY
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
      (hcont.continuousAt.eventually (lt_mem_nhds (half_lt_self hv)))
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (max_lt hs0 (by linarith : s - ρ < s))
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (by linarith : s < s + ρ)
    obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (half_pos hv)
    have ha0 : (0 : ℝ) ≤ a := (le_max_left _ _).trans ha1.le
    have has : s - ρ < a := lt_of_le_of_lt (le_max_right _ _) ha1
    refine Set.mem_iUnion.2 ⟨(a, b, d), ⟨ha0, by linarith, hd1, fun r hr1 hr2 => ?_⟩, ha2, hb1.le⟩
    have : dist r s < ρ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    exact (hd2.trans (hball this)).le
  unfold clockIntegral
  apply integral_eq_zero_of_ae
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 key] with s hs hsI
  simp only [not_and, not_not] at hs
  simp [hs hsI.1]

end Prob

end PeskirShiryaev.LocalTime.LT.LAux

namespace PeskirShiryaev.LocalTime.LT

variable {Ω : Type*} [MeasurableSpace Ω]

theorem tanaka_localTime_pf {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {Y M : ℝ≥0 → Ω → ℝ} {Q W₁ W₂ : IncreasingClock Ω}
    (hYc : ∀ ω, Continuous (fun t => Y t ω)) (hYa : Adapted ℱ Y)
    (hMQ : HasBracket P ℱ M Q) (hW₁ : Adapted ℱ W₁.value) (hW₂ : Adapted ℱ W₂.value)
    (hdec : ∀ᵐ ω ∂P, ∀ t, Y t ω = Y 0 ω + M t ω + W₁.value t ω - W₂.value t ω) :
    ∃ (ℓ : IncreasingClock Ω) (Zs : ℝ≥0 → Ω → ℝ),
      Adapted ℱ ℓ.value ∧ (∀ ω, Continuous (fun t => Zs t ω)) ∧
      IsStochInt P ℱ M Q (fun s ω => Real.sign (Y s ω)) Zs ∧
      (∀ᵐ ω ∂P, ∀ t, |Y t ω| = |Y 0 ω| + Zs t ω +
        (clockIntegral W₁ (fun s w => Real.sign (Y s w)) t ω -
          clockIntegral W₂ (fun s w => Real.sign (Y s w)) t ω) + ℓ.value t ω) ∧
      (∀ t, TendstoInMeasure P
        (fun ε : ℝ => fun ω => (2 * ε)⁻¹ * clockIntegral Q
          (fun s w => if -ε < Y s w ∧ Y s w < ε then 1 else 0) t ω)
        (𝓝[>] (0 : ℝ)) (ℓ.value t)) ∧
      (∀ᵐ ω ∂P, ∀ t, clockIntegral Q (fun s w => if Y s w = 0 then 1 else 0) t ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ t, clockIntegral ℓ (fun s w => if Y s w = 0 then 0 else 1) t ω = 0) := by
  have h : LAux.Hyp P ℱ Y M Q W₁ W₂ := ⟨hcomplete, hYc, hYa, hMQ, hW₁, hW₂, hdec⟩
  obtain ⟨Zs, hZsc, hZs⟩ := LAux.exists_Zs h
  obtain ⟨ℓ, hℓa, hℓ⟩ := LAux.exists_clock h hZsc hZs
  refine ⟨ℓ, Zs, hℓa, hZsc, hZs, ?_, fun t => ?_, LAux.zero_occ h hZs, LAux.support_null h hZs hℓ⟩
  · filter_upwards [hℓ] with ω hω t
    rw [hω t]; simp only [LAux.ell]; ring
  · refine (LAux.tim_filter_of_seq (f := fun ε : ℝ => fun ω => (2 * ε)⁻¹ * clockIntegral Q
      (fun s w => LAux.strip ε (Y s w)) t ω) (fun u hu hu0 =>
        LAux.strip_tendsto_seq h hZs hu hu0 t)).congr_right ?_
    filter_upwards [hℓ] with ω hω
    exact (hω t).symm

end PeskirShiryaev.LocalTime.LT

end

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {Y M : ℝ≥0 → Ω → ℝ} {Q W₁ W₂ : IncreasingClock Ω}
    (hYc : ∀ ω, Continuous (fun t => Y t ω)) (hYa : Adapted ℱ Y)
    (hMQ : HasBracket P ℱ M Q) (hW₁ : Adapted ℱ W₁.value) (hW₂ : Adapted ℱ W₂.value)
    (hdec : ∀ᵐ ω ∂P, ∀ t, Y t ω = Y 0 ω + M t ω + W₁.value t ω - W₂.value t ω) :
    ∃ (ℓ : IncreasingClock Ω) (Zs : ℝ≥0 → Ω → ℝ),
      Adapted ℱ ℓ.value ∧ (∀ ω, Continuous (fun t => Zs t ω)) ∧
      IsStochInt P ℱ M Q (fun s ω => Real.sign (Y s ω)) Zs ∧
      (∀ᵐ ω ∂P, ∀ t, |Y t ω| = |Y 0 ω| + Zs t ω +
        (clockIntegral W₁ (fun s w => Real.sign (Y s w)) t ω -
          clockIntegral W₂ (fun s w => Real.sign (Y s w)) t ω) + ℓ.value t ω) ∧
      (∀ t, TendstoInMeasure P
        (fun ε : ℝ => fun ω => (2 * ε)⁻¹ * clockIntegral Q
          (fun s w => if -ε < Y s w ∧ Y s w < ε then 1 else 0) t ω)
        (𝓝[>] (0 : ℝ)) (ℓ.value t)) ∧
      (∀ᵐ ω ∂P, ∀ t, clockIntegral Q (fun s w => if Y s w = 0 then 1 else 0) t ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ t, clockIntegral ℓ (fun s w => if Y s w = 0 then 0 else 1) t ω = 0) :=
  PeskirShiryaev.LocalTime.LT.tanaka_localTime_pf hcomplete hYc hYa hMQ hW₁ hW₂ hdec
