-- Prove2me | solution 1 for BauerleRiederMDP.AmericanPut.theorem_11_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:08:24.489342+00:00
-- url     : https://prove2.me/submissions/0851c712-38ca-4fff-ab7b-21151b5a300b

import Mathlib
import Definitions.hex_03.hex_20.Def_BauerleRiederMDP_AmericanPut_CreditModel_IsUpperBoundingFunction
import Definitions.hex_e1.hex_48.Def_BauerleRiederMDP_AmericanPut_IsStochasticallyMonotone
import Definitions.hex_ea.hex_01.Def_BauerleRiederMDP_AmericanPut_CreditModel_J
import Definitions.hex_6c.hex_72.Def_BauerleRiederMDP_AmericanPut_CreditModel_policyValue

open MeasureTheory ProbabilityTheory

namespace BauerleRiederMDP.AmericanPut.CRSol

/-- Down-sets of `ℝ` and stochastic order: if `ν(-∞,t] ≤ μ(-∞,t]` for all `t`, then `ν D ≤ μ D`
for every measurable down-set `D`. -/
lemma down_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ t, ν (Set.Iic t) ≤ μ (Set.Iic t)) (D : Set ℝ)
    (hD : ∀ x y, y ≤ x → x ∈ D → y ∈ D) : ν D ≤ μ D := by
  by_cases huniv : D = Set.univ
  · rw [huniv, measure_univ, measure_univ]
  by_cases hemp : D = ∅
  · rw [hemp, measure_empty]; exact bot_le
  obtain ⟨y, hy⟩ : ∃ y, y ∉ D := by
    by_contra hc; push Not at hc; exact huniv (Set.eq_univ_of_forall hc)
  have hbdd : BddAbove D := ⟨y, fun d hd => by
    by_contra hlt; push Not at hlt; exact hy (hD d y hlt.le hd)⟩
  have hne : D.Nonempty := Set.nonempty_iff_ne_empty.2 hemp
  set s := sSup D
  by_cases hs : s ∈ D
  · have : D = Set.Iic s := by
      ext x; constructor
      · intro hx; exact le_csSup hbdd hx
      · intro hx; exact hD s x hx hs
    rw [this]; exact h s
  · have : D = Set.Iio s := by
      ext x; constructor
      · intro hx; exact lt_of_le_of_ne (le_csSup hbdd hx) (fun he => hs (he ▸ hx : sSup D ∈ D))
      · intro hx
        obtain ⟨d, hd, hxd⟩ := exists_lt_of_lt_csSup hne hx
        exact hD d x hxd.le hd
    rw [this]
    have hU : Set.Iio s = ⋃ n : ℕ, Set.Iic (s - 1 / ((n : ℝ) + 1)) := by
      ext x; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hmono : Monotone fun n : ℕ => Set.Iic (s - 1 / ((n : ℝ) + 1)) := by
      intro m n hmn
      apply Set.Iic_subset_Iic.2
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    rw [hU, hmono.measure_iUnion, hmono.measure_iUnion]
    exact iSup_mono fun n => h _

/-- First-order stochastic dominance for monotone nonnegative functions (lower integrals). -/
lemma lintegral_mono_st (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ t, ν (Set.Iic t) ≤ μ (Set.Iic t)) {f : ℝ → ℝ} (hf : Monotone f) (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
  rw [lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hf0) hfm.aemeasurable,
    lintegral_eq_lintegral_meas_lt ν (Filter.Eventually.of_forall hf0) hfm.aemeasurable]
  apply lintegral_mono
  intro t
  show μ {a | t < f a} ≤ ν {a | t < f a}
  have hmeas : MeasurableSet {a : ℝ | f a ≤ t} := measurableSet_le hfm measurable_const
  have hc : {a : ℝ | t < f a} = {a : ℝ | f a ≤ t}ᶜ := by
    ext a; simp [not_le]
  rw [hc, prob_compl_eq_one_sub hmeas, prob_compl_eq_one_sub hmeas]
  apply tsub_le_tsub_left
  exact down_le μ ν h _ (fun x y hxy hx => le_trans (hf hxy) hx)

lemma integral_mono_st (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ t, ν (Set.Iic t) ≤ μ (Set.Iic t)) {f : ℝ → ℝ} (hf : Monotone f) (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hint : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
      hfm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
      hfm.aestronglyMeasurable]
  have hfin : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0)).1 hint.2).ne
  exact ENNReal.toReal_mono hfin (lintegral_mono_st μ ν h hf hfm hf0)

lemma measurable_integral_kernel (κ : Kernel ℝ ℝ) [IsSFiniteKernel κ] {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun x => ∫ y, f y ∂κ x :=
  ((hf.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

/-- Down-sets of `ℝ` are threshold sets. -/
lemma downset_threshold (D : Set ℝ) (hD : ∀ x y, y ≤ x → x ∈ D → y ∈ D) :
    D = {x : ℝ | (x : EReal) < sSup ((fun x : ℝ => (x : EReal)) '' D)} ∨
      D = {x : ℝ | (x : EReal) ≤ sSup ((fun x : ℝ => (x : EReal)) '' D)} := by
  set s := sSup ((fun x : ℝ => (x : EReal)) '' D)
  by_cases hs : ∃ x0 ∈ D, (x0 : EReal) = s
  · right
    obtain ⟨x0, hx0, he⟩ := hs
    ext x; constructor
    · intro hx; exact le_sSup (s := (fun x : ℝ => (x : EReal)) '' D) (Set.mem_image_of_mem _ hx)
    · intro hx
      rw [← he] at hx
      exact hD x0 x (EReal.coe_le_coe_iff.1 hx) hx0
  · left
    push Not at hs
    ext x; constructor
    · intro hx; exact lt_of_le_of_ne (le_sSup (s := (fun x : ℝ => (x : EReal)) '' D) (Set.mem_image_of_mem _ hx)) (hs x hx)
    · intro hx
      obtain ⟨e, ⟨d, hd, rfl⟩, hxd⟩ := lt_sSup_iff.1 (show (x : EReal) < s from hx)
      exact hD d x (EReal.coe_lt_coe_iff.1 hxd).le hd

end BauerleRiederMDP.AmericanPut.CRSol


open MeasureTheory ProbabilityTheory

namespace BauerleRiederMDP.AmericanPut.CRSol

variable (M : CreditModel)

instance (x : ℝ) : IsProbabilityMeasure (M.QX x) := by
  haveI := M.isMarkovKernel_QX; infer_instance

instance : IsSFiniteKernel M.QX := by
  haveI := M.isMarkovKernel_QX; infer_instance

lemma J_zero (x : ℝ) : M.J 0 x = 0 := rfl
lemma J_succ (n : ℕ) (x : ℝ) :
    M.J (n + 1) x = max 0 (M.c x + M.beta * ∫ y, M.J n y ∂(M.QX x)) := rfl

/-- Bounds under an upper bounding function. -/
noncomputable def Cb (cr αb : ℝ) (β : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => cr + β * αb * Cb cr αb β n

lemma Cb_nonneg {cr αb β : ℝ} (hcr : 0 ≤ cr) (hα : 0 ≤ αb) (hβ : 0 ≤ β) (n : ℕ) :
    0 ≤ Cb cr αb β n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => simp only [Cb]; positivity

lemma integrable_of_bound {b : ℝ → ℝ} (hbm : Measurable b) (hb0 : ∀ x, 0 ≤ b x) {αb : ℝ}
    (hint : ∀ x, ∫⁻ y, ENNReal.ofReal (b y) ∂(M.QX x) ≤ ENNReal.ofReal (αb * b x)) (x : ℝ) :
    Integrable b (M.QX x) := by
  refine ⟨hbm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hb0)]
  exact lt_of_le_of_lt (hint x) ENNReal.ofReal_lt_top

lemma integral_b_le {b : ℝ → ℝ} (hbm : Measurable b) (hb0 : ∀ x, 0 ≤ b x) {αb : ℝ} (hα : 0 ≤ αb)
    (hint : ∀ x, ∫⁻ y, ENNReal.ofReal (b y) ∂(M.QX x) ≤ ENNReal.ofReal (αb * b x)) (x : ℝ) :
    ∫ y, b y ∂(M.QX x) ≤ αb * b x := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hb0) hbm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hα (hb0 x)) (hint x)

lemma J_props {b : ℝ → ℝ} (hb : M.IsUpperBoundingFunction b) :
    ∃ C : ℕ → ℝ, ∀ n, 0 ≤ C n ∧ Measurable (M.J n) ∧ (∀ x, 0 ≤ M.J n x) ∧
      ∀ x, M.J n x ≤ C n * b x := by
  obtain ⟨hbm, hb0, cr, αb, hcr, hα, hc, hint⟩ := hb
  have hβ := M.beta_pos
  refine ⟨Cb cr αb M.beta, fun n => ?_⟩
  induction n with
  | zero =>
    refine ⟨le_rfl, measurable_const, fun x => le_rfl, fun x => ?_⟩
    simp [J_zero, Cb]
  | succ n ih =>
    obtain ⟨hC, hm, h0, hle⟩ := ih
    have hJint : ∀ x, Integrable (M.J n) (M.QX x) := fun x =>
      Integrable.mono' ((integrable_of_bound M hbm hb0 hint x).const_mul (Cb cr αb M.beta n))
        hm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (h0 y)]; exact hle y)
    refine ⟨Cb_nonneg hcr hα hβ.le _, ?_, fun x => le_max_left _ _, fun x => ?_⟩
    · show Measurable fun x => max 0 (M.c x + M.beta * ∫ y, M.J n y ∂(M.QX x))
      exact measurable_const.max (M.measurable_c.add
        (measurable_const.mul (measurable_integral_kernel M.QX hm)))
    · rw [J_succ]
      have h1 : ∫ y, M.J n y ∂(M.QX x) ≤ Cb cr αb M.beta n * (αb * b x) := by
        calc ∫ y, M.J n y ∂(M.QX x) ≤ ∫ y, Cb cr αb M.beta n * b y ∂(M.QX x) :=
              integral_mono (hJint x) ((integrable_of_bound M hbm hb0 hint x).const_mul _) hle
          _ = Cb cr αb M.beta n * ∫ y, b y ∂(M.QX x) := integral_const_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (integral_b_le M hbm hb0 hα hint x) hC
      have h2 : M.c x ≤ cr * b x := (le_max_left _ _).trans (hc x)
      simp only [Cb]
      apply max_le
      · have := Cb_nonneg hcr hα hβ.le (n + 1); simp only [Cb] at this
        exact mul_nonneg this (hb0 x)
      · have h3 := mul_le_mul_of_nonneg_left h1 hβ.le
        nlinarith

end BauerleRiederMDP.AmericanPut.CRSol


open MeasureTheory ProbabilityTheory

namespace BauerleRiederMDP.AmericanPut.CRSol

lemma J_integrable (M : CreditModel) {b : ℝ → ℝ} (hb : M.IsUpperBoundingFunction b)
    {C : ℕ → ℝ} (hC : ∀ n, 0 ≤ C n ∧ Measurable (M.J n) ∧ (∀ x, 0 ≤ M.J n x) ∧
      ∀ x, M.J n x ≤ C n * b x) (n : ℕ) (x : ℝ) : Integrable (M.J n) (M.QX x) := by
  obtain ⟨hbm, hb0, cr, αb, hcr, hα, hc, hint⟩ := hb
  obtain ⟨_, hm, h0, hle⟩ := hC n
  exact Integrable.mono' ((integrable_of_bound M hbm hb0 hint x).const_mul (C n))
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 y)]; exact hle y)

end BauerleRiederMDP.AmericanPut.CRSol

open BauerleRiederMDP.AmericanPut BauerleRiederMDP.AmericanPut.CRSol in
open Classical in
theorem solution (M : CreditModel) (hb : ∃ b : ℝ → ℝ, M.IsUpperBoundingFunction b)
    (hc : Monotone M.c) (hQ : IsStochasticallyMonotone M.QX) (N : ℕ) :
    -- a)
    ((∀ n : ℕ, Monotone (M.J n)) ∧ ∀ m n : ℕ, m ≤ n → ∀ x : ℝ, M.J m x ≤ M.J n x) ∧
    -- b) (corrected: strict or non-strict threshold)
    ∃ (xstar : ℕ → EReal) (S : ℕ → Set ℝ),
      (∀ m n : ℕ, 1 ≤ m → m ≤ n → n ≤ N → xstar n ≤ xstar m) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ N →
        S n = {x : ℝ | (x : EReal) < xstar n} ∨ S n = {x : ℝ | (x : EReal) ≤ xstar n}) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ x : ℝ,
        (if x ∈ S n then 0 else M.c x + M.beta * ∫ y, M.J (n - 1) y ∂(M.QX x)) = M.J n x) ∧
      ∀ x : ℝ, M.policyValue S N x = M.J N x := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨C, hC⟩ := J_props M hb
  have hβ := M.beta_pos
  have hint := J_integrable M hb hC
  have hmeas : ∀ n, Measurable (M.J n) := fun n => (hC n).2.1
  have hnn : ∀ n x, 0 ≤ M.J n x := fun n => (hC n).2.2.1
  -- monotone in x
  have monoX : ∀ n, Monotone (M.J n) := by
    intro n
    induction n with
    | zero => intro x y _; exact le_rfl
    | succ n ih =>
      intro x y hxy
      rw [J_succ, J_succ]
      exact max_le_max le_rfl (add_le_add (hc hxy) (mul_le_mul_of_nonneg_left
        (integral_mono_st (M.QX x) (M.QX y) (hQ x y hxy) ih (hmeas n) (hnn n) (hint n y)) hβ.le))
  -- monotone in n
  have monoS : ∀ n x, M.J n x ≤ M.J (n + 1) x := by
    intro n
    induction n with
    | zero => intro x; exact hnn 1 x
    | succ n ih =>
      intro x
      rw [J_succ M (n + 1), J_succ M n]
      exact max_le_max le_rfl (add_le_add_right (mul_le_mul_of_nonneg_left
        (integral_mono (hint n x) (hint (n + 1) x) ih) hβ.le) _)
  have monoN : ∀ m n : ℕ, m ≤ n → ∀ x : ℝ, M.J m x ≤ M.J n x := by
    intro m n hmn x
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (monoS _ x)
  refine ⟨⟨monoX, monoN⟩, ?_⟩
  let cont : ℕ → ℝ → ℝ := fun n x => M.c x + M.beta * ∫ y, M.J (n - 1) y ∂(M.QX x)
  let S : ℕ → Set ℝ := fun n => {x | cont n x ≤ 0}
  have contX : ∀ n, Monotone (cont n) := fun n x y hxy =>
    add_le_add (hc hxy) (mul_le_mul_of_nonneg_left
      (integral_mono_st (M.QX x) (M.QX y) (hQ x y hxy) (monoX _) (hmeas _) (hnn _) (hint _ y)) hβ.le)
  have contN : ∀ m n, m ≤ n → ∀ x, cont m x ≤ cont n x := fun m n hmn x =>
    add_le_add_right (mul_le_mul_of_nonneg_left
      (integral_mono (hint _ x) (hint _ x) (monoN _ _ (Nat.sub_le_sub_right hmn 1))) hβ.le) _
  have hJcont : ∀ n, 1 ≤ n → ∀ x, M.J n x = max 0 (cont n x) := by
    intro n hn x
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [J_succ]
    simp only [cont, Nat.add_sub_cancel]
  have hite : ∀ n, 1 ≤ n → ∀ x,
      (if x ∈ S n then 0 else cont n x) = M.J n x := by
    intro n hn x
    rw [hJcont n hn x]
    split_ifs with h
    · exact (max_eq_left h).symm
    · exact (max_eq_right (le_of_lt (not_le.1 h))).symm
  have hdown : ∀ n x y, y ≤ x → x ∈ S n → y ∈ S n := fun n x y hyx hx =>
    le_trans (contX n hyx) hx
  refine ⟨fun n => sSup ((fun x : ℝ => (x : EReal)) '' S n), S, ?_, ?_, ?_, ?_⟩
  · intro m n hm hmn _
    apply sSup_le_sSup
    apply Set.image_mono
    intro x hx
    exact le_trans (contN m n hmn x) hx
  · intro n _ _
    exact downset_threshold (S n) (hdown n)
  · intro n hn _ x
    exact hite n hn x
  · have key : ∀ n x, M.policyValue S n x = M.J n x := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        have hf : (fun y => M.policyValue S n y) = M.J n := funext ih
        change (if x ∈ S (n + 1) then 0 else
          M.c x + M.beta * ∫ y, M.policyValue S n y ∂(M.QX x)) = M.J (n + 1) x
        rw [hf]
        exact hite (n + 1) (by omega) x
    exact key N
