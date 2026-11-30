-- Prove2me | solution 1 for MinimaxAltRegret.Main.cube_short_horizon_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:19:12.947827+00:00
-- url     : https://prove2.me/submissions/d20593bc-e63f-4ef4-9151-ec7d47b55a38

import Mathlib
import Definitions.hex_ba.hex_eb.Def_MinimaxAltRegret_Main_LowerConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main.E1cube

open MinimaxAltRegret.Main

lemma regret_eq_add {A : Type} (X : Set A) (hX : X.Nonempty) (T : ℕ) (f : ℕ → A → ℝ)
    (x : ℕ → A) (hf : ∀ t < T, ∀ u ∈ X, 0 ≤ f t u) :
    alternatingRegret X T f x = (∑ t ∈ Finset.range T, (f t (x t) + f t (x (t+1)))) +
      sSup ((fun u => -(2 * ∑ t ∈ Finset.range T, f t u)) '' X) := by
  unfold alternatingRegret
  set a := ∑ t ∈ Finset.range T, (f t (x t) + f t (x (t+1)))
  set g := fun u => -(2 * ∑ t ∈ Finset.range T, f t u)
  have hfun : (fun u => ∑ t ∈ Finset.range T, (f t (x t) + f t (x (t+1)) - 2 * f t u))
      = fun u => a + g u := by
    funext u; simp only [a, g, Finset.sum_sub_distrib, Finset.mul_sum]; ring
  rw [hfun]
  have hbdd : BddAbove (g '' X) := ⟨0, by
    rintro _ ⟨u, hu, rfl⟩
    have := Finset.sum_nonneg (fun t ht => hf t (Finset.mem_range.1 ht) u hu)
    simp only [g]; linarith⟩
  have hbdd2 : BddAbove ((fun u => a + g u) '' X) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨a + M, by rintro _ ⟨u, hu, rfl⟩; have := hM ⟨u, hu, rfl⟩; simp only; linarith⟩
  apply le_antisymm
  · apply csSup_le (hX.image _)
    rintro _ ⟨u, hu, rfl⟩
    have := le_csSup hbdd ⟨u, hu, rfl⟩
    simp only; linarith
  · have : sSup (g '' X) ≤ sSup ((fun u => a + g u) '' X) - a := by
      apply csSup_le (hX.image g)
      rintro _ ⟨u, hu, rfl⟩
      have := le_csSup hbdd2 ⟨u, hu, rfl⟩
      simp only at this ⊢; linarith
    linarith

lemma response_congr {A L Ω : Type} [MeasurableSpace A] [MeasurableSpace Ω]
    (learner : HistoryLearner A L Ω) (f f' : ℕ → L) (t : ℕ) (h : ∀ i < t, f i = f' i) :
    response learner f t = response learner f' t := by
  funext ω; unfold response; congr 1; funext i; exact h i i.isLt

lemma continuous_coordinate (d k : ℕ) : Continuous (fun x : Point d => coordinate x k) := by
  unfold coordinate; split_ifs <;> fun_prop

lemma coordinate_comb (d k : ℕ) (a b : ℝ) (x y : Point d) :
    coordinate (a • x + b • y) k = a * coordinate x k + b * coordinate y k := by
  unfold coordinate; split_ifs <;> simp

def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by unfold sgn; split_ifs <;> norm_num

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by unfold sgn; split_ifs <;> norm_num

/-- Coordinatewise affine losses of the short-horizon construction. -/
def cubeLoss (d K : ℕ) (b : ℕ → Bool) (t : ℕ) (x : Point d) : ℝ :=
  if t < K then (1 + sgn (b t) * coordinate x t) / 2 else 0

lemma cubeLoss_update_ne (d K : ℕ) (b : ℕ → Bool) (k : ℕ) (v : Bool) (t : ℕ) (h : t ≠ k) :
    cubeLoss d K (Function.update b k v) t = cubeLoss d K b t := by
  funext x; unfold cubeLoss; rw [Function.update_of_ne h]

def cube (d : ℕ) : Set (Point d) := {x | ∀ i, |x i| ≤ 1}

lemma abs_coordinate_le (d k : ℕ) (x : Point d) (hx : x ∈ cube d) : |coordinate x k| ≤ 1 := by
  unfold coordinate; split_ifs
  · exact hx _
  · simp

lemma cubeLoss_mem (d K : ℕ) (b : ℕ → Bool) (t : ℕ) (x : Point d) (hx : x ∈ cube d) :
    cubeLoss d K b t x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cubeLoss; split_ifs
  · have h1 := abs_coordinate_le d t x hx
    have h2 : |sgn (b t) * coordinate x t| ≤ 1 := by rw [abs_mul, abs_sgn]; linarith
    rw [abs_le] at h2
    constructor <;> linarith
  · simp

lemma convex_cube (d : ℕ) : Convex ℝ (cube d) := by
  intro x hx y hy a b ha hb hab i
  have h1 := hx i; have h2 := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

lemma cubeLoss_continuous (d K : ℕ) (b : ℕ → Bool) (t : ℕ) :
    Continuous (cubeLoss d K b t) := by
  unfold cubeLoss; split_ifs
  · have := continuous_coordinate d t; fun_prop
  · exact continuous_const

lemma cubeLoss_convex (d K : ℕ) (b : ℕ → Bool) (t : ℕ) :
    ConvexOn ℝ (cube d) (cubeLoss d K b t) := by
  refine ⟨convex_cube d, fun x _ y _ a c ha hc hac => ?_⟩
  apply le_of_eq
  unfold cubeLoss
  split_ifs
  · rw [coordinate_comb]; simp only [smul_eq_mul]
    have : c = 1 - a := by linarith
    subst this; ring
  · simp

theorem main :
  ∀ (d T : ℕ), ∀ X : Set (Point d), X = {x | ∀ i, |x i| ≤ 1} →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (learner : HistoryLearner X (Point d → ℝ) Ω),
      ∃ f : ℕ → Point d → ℝ, continuousLosses01 X T f ∧
        Integrable (fun ω => alternatingRegret X T f
          (fun t => (response learner f t ω).val)) μ ∧
        (min (T : ℝ) (d : ℝ)) / 2 ≤
          ∫ ω, alternatingRegret X T f (fun t => (response learner f t ω).val) ∂μ := by
  intro d T X hX Ω _ μ _ learner
  change X = cube d at hX
  subst hX
  set K := min T d with hK
  -- measurability of actions
  have hmeas : ∀ (f : ℕ → Point d → ℝ) t,
      Measurable (fun ω => (response learner f t ω).val) := fun f t =>
    measurable_subtype_coe.comp (learner.measurable_choose _ _)
  have hcoordint : ∀ (f : ℕ → Point d → ℝ) t k,
      Integrable (fun ω => coordinate (response learner f t ω).val k) μ := by
    intro f t k
    refine Integrable.of_bound
      (((continuous_coordinate d k).measurable.comp (hmeas f t)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]; exact abs_coordinate_le d k _ (response learner f t ω).property
  have hlossint : ∀ b t s,
      Integrable (fun ω => cubeLoss d K b t (response learner (cubeLoss d K b) s ω).val) μ := by
    intro b t s
    refine Integrable.of_bound
      (((cubeLoss_continuous d K b t).measurable.comp (hmeas _ s)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω => ?_)
    have := cubeLoss_mem d K b t _ (response learner (cubeLoss d K b) s ω).property
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]
  -- greedy choice of signs
  have claim : ∀ k ≤ K, ∃ b : ℕ → Bool, ∀ t < k, (1/2 : ℝ) ≤
      ∫ ω, cubeLoss d K b t (response learner (cubeLoss d K b) t ω).val ∂μ := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ => true, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨b, hb⟩ := ih (by omega)
      set m := ∫ ω, coordinate (response learner (cubeLoss d K b) k ω).val k ∂μ
      set b' := Function.update b k (decide (0 ≤ m))
      have hresp : ∀ t ≤ k, response learner (cubeLoss d K b') t =
          response learner (cubeLoss d K b) t := by
        intro t ht
        apply response_congr
        intro i hi
        exact cubeLoss_update_ne d K b k _ i (by omega)
      refine ⟨b', fun t ht => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
      · rw [hresp t ht.le, cubeLoss_update_ne d K b k _ t (by omega)]
        exact hb t ht
      · subst ht
        rw [hresp t le_rfl]
        have hkK : t < K := by omega
        have hb't : b' t = decide (0 ≤ m) := by simp [b']
        have : (fun ω => cubeLoss d K b' t (response learner (cubeLoss d K b) t ω).val) =
            fun ω => 1/2 + (sgn (decide (0 ≤ m)) / 2) *
              coordinate (response learner (cubeLoss d K b) t ω).val t := by
          funext ω; unfold cubeLoss; rw [if_pos hkK, hb't]; ring
        rw [this, integral_add (integrable_const _) ((hcoordint _ t t).const_mul _),
          integral_const_mul, integral_const]
        simp only [probReal_univ, smul_eq_mul, one_mul]
        have : 0 ≤ sgn (decide (0 ≤ m)) * m := by
          unfold sgn; by_cases h : 0 ≤ m
          · simp [h]
          · simp [h]; linarith
        change 1/2 ≤ 1/2 + sgn (decide (0 ≤ m)) / 2 * m
        nlinarith
  obtain ⟨b, hb⟩ := claim K le_rfl
  set f := cubeLoss d K b
  have hfnn : ∀ t < T, ∀ u ∈ cube d, 0 ≤ f t u := fun t _ u hu => (cubeLoss_mem d K b t u hu).1
  have hne : (cube d).Nonempty := ⟨0, fun i => by simp⟩
  refine ⟨f, fun t _ => ⟨(cubeLoss_continuous d K b t).continuousOn, cubeLoss_convex d K b t,
    fun x hx => cubeLoss_mem d K b t x hx⟩, ?_⟩
  set A : Ω → ℝ := fun ω => ∑ t ∈ Finset.range T,
    (f t (response learner f t ω).val + f t (response learner f (t+1) ω).val)
  set C := sSup ((fun u => -(2 * ∑ t ∈ Finset.range T, f t u)) '' cube d)
  have hR : (fun ω => alternatingRegret (cube d) T f (fun t => (response learner f t ω).val))
      = fun ω => A ω + C := by
    funext ω; exact regret_eq_add (cube d) hne T f _ hfnn
  have hAint : Integrable A μ :=
    integrable_finsetSum _ (fun t _ => (hlossint b t t).add (hlossint b t (t+1)))
  rw [hR]
  refine ⟨hAint.add (integrable_const C), ?_⟩
  rw [integral_add hAint (integrable_const C), integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  -- C ≥ 0 via the comparator u*
  set ustar : Point d := WithLp.toLp 2 (fun i : Fin d => if (i : ℕ) < K then -sgn (b i) else 0)
  have hustar : ustar ∈ cube d := by
    intro i; simp only [ustar]; split_ifs <;> simp [abs_sgn]
  have hfu : ∀ t, f t ustar = 0 := by
    intro t; simp only [f, cubeLoss]; split_ifs with h
    · have htd : t < d := lt_of_lt_of_le h (min_le_right _ _)
      have : coordinate ustar t = -sgn (b t) := by
        simp [coordinate, htd, ustar, h]
      rw [this]; have := sgn_sq (b t); linarith
    · rfl
  have hC : 0 ≤ C := by
    have hbdd : BddAbove ((fun u => -(2 * ∑ t ∈ Finset.range T, f t u)) '' cube d) :=
      ⟨0, by
        rintro _ ⟨u, hu, rfl⟩
        have := Finset.sum_nonneg (fun t ht => hfnn t (Finset.mem_range.1 ht) u hu)
        simp only; linarith⟩
    have := le_csSup hbdd ⟨ustar, hustar, rfl⟩
    simp only [hfu, Finset.sum_const_zero, mul_zero, neg_zero] at this
    exact this
  -- A ≥ sum over first K rounds
  have hAge : ∀ ω, ∑ t ∈ Finset.range K, f t (response learner f t ω).val ≤ A ω := by
    intro ω
    calc ∑ t ∈ Finset.range K, f t (response learner f t ω).val
        ≤ ∑ t ∈ Finset.range T, f t (response learner f t ω).val := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro t ht; simp only [Finset.mem_range] at ht ⊢; omega
          · intro t ht _
            exact hfnn t (Finset.mem_range.1 ht) _ (response learner f t ω).property
      _ ≤ A ω := by
          apply Finset.sum_le_sum; intro t ht
          have := hfnn t (Finset.mem_range.1 ht) _ (response learner f (t+1) ω).property
          linarith
  have hint : (K : ℝ) / 2 ≤ ∫ ω, A ω ∂μ := by
    calc (K : ℝ) / 2 = ∑ t ∈ Finset.range K, (1/2 : ℝ) := by simp; ring
      _ ≤ ∑ t ∈ Finset.range K, ∫ ω, f t (response learner f t ω).val ∂μ :=
          Finset.sum_le_sum (fun t ht => hb t (Finset.mem_range.1 ht))
      _ = ∫ ω, ∑ t ∈ Finset.range K, f t (response learner f t ω).val ∂μ :=
          (integral_finsetSum _ (fun t _ => hlossint b t t)).symm
      _ ≤ ∫ ω, A ω ∂μ := integral_mono (integrable_finsetSum _ (fun t _ => hlossint b t t))
          hAint hAge
  have : (min (T : ℝ) (d : ℝ)) = (K : ℝ) := by simp [hK]
  rw [this]; linarith

end MinimaxAltRegret.Main.E1cube

open MinimaxAltRegret.Main in
theorem solution :
  ∀ (d T : ℕ), ∀ X : Set (Point d), X = {x | ∀ i, |x i| ≤ 1} →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (learner : HistoryLearner X (Point d → ℝ) Ω),
      ∃ f : ℕ → Point d → ℝ, continuousLosses01 X T f ∧
        Integrable (fun ω => alternatingRegret X T f
          (fun t => (response learner f t ω).val)) μ ∧
        (min (T : ℝ) (d : ℝ)) / 2 ≤
          ∫ ω, alternatingRegret X T f (fun t => (response learner f t ω).val) ∂μ :=
  MinimaxAltRegret.Main.E1cube.main
