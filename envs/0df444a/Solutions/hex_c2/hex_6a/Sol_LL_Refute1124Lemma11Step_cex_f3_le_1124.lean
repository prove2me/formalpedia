-- Prove2me | solution 1 for LL_Refute1124Lemma11Step.cex_f3_le_1124
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-27T18:42:26.452984+00:00
-- url     : https://prove2.me/submissions/6d8d4c6d-5394-41d9-a92b-779a576f365d

import Mathlib
import Definitions.hex_16.hex_1b.Def_LL_Refute1124Lemma11Step_bjsF306

open Finset Real

namespace Sol_LL_Refute1124Lemma11Step

open LL_Refute1124Lemma11Step MeasureTheory Set

noncomputable section

lemma f1_eq (s : ℝ) : bjsF306 1 s = if s ≤ 3 then (3 - s) / s else 0 := rfl

lemma f2_eq' (s : ℝ) : bjsF306 2 s =
    if Odd (0 + 2) ∧ s ≤ 3 then (∫ t in Set.Ioi (3 : ℝ), bjsF306 1 (t - 1)) / s
    else (∫ t in Set.Ioi s, bjsF306 1 (t - 1)) / s := rfl

lemma f2_eq (s : ℝ) : bjsF306 2 s = (∫ t in Ioi s, bjsF306 1 (t - 1)) / s := by
  rw [f2_eq', if_neg (fun h => absurd h.1 (by decide))]

lemma f3_eq' : bjsF306 3 1 =
    if Odd (1 + 2) ∧ (1 : ℝ) ≤ 3 then (∫ t in Set.Ioi (3 : ℝ), bjsF306 2 (t - 1)) / 1
    else (∫ t in Set.Ioi (1 : ℝ), bjsF306 2 (t - 1)) / 1 := rfl

lemma f3_eq : bjsF306 3 1 = ∫ t in Ioi (3 : ℝ), bjsF306 2 (t - 1) := by
  rw [f3_eq', if_pos ⟨by decide, by norm_num⟩, div_one]

def g (s : ℝ) : ℝ := if s ≤ 4 then (20 - 9 * s + s ^ 2) / 3 else 0
def Q (u : ℝ) : ℝ := 88 / 9 - 20 * u / 3 + 3 * u ^ 2 / 2 - u ^ 3 / 9
def h (t : ℝ) : ℝ := if t ≤ 5 then Q (t - 1) * (7 - t) / 8 else 0
def Fg (s : ℝ) : ℝ := 20 / 3 * s - 3 / 2 * s ^ 2 + 1 / 9 * s ^ 3
def A (t : ℝ) : ℝ :=
  2275 / 144 * t - 1585 / 288 * t ^ 2 + 137 / 144 * t ^ 3 - 47 / 576 * t ^ 4 + 1 / 360 * t ^ 5

lemma hFg (s : ℝ) : HasDerivAt Fg ((20 - 9 * s + s ^ 2) / 3) s := by
  have h1 := (hasDerivAt_id' s).const_mul (20 / 3 : ℝ)
  have h2 := (hasDerivAt_pow 2 s).const_mul (3 / 2 : ℝ)
  have h3 := (hasDerivAt_pow 3 s).const_mul (1 / 9 : ℝ)
  exact ((h1.fun_sub h2).fun_add h3).congr_deriv (by norm_num <;> ring)

lemma hA (t : ℝ) : HasDerivAt A (Q (t - 1) * (7 - t) / 8) t := by
  have h1 := (hasDerivAt_id' t).const_mul (2275 / 144 : ℝ)
  have h2 := (hasDerivAt_pow 2 t).const_mul (1585 / 288 : ℝ)
  have h3 := (hasDerivAt_pow 3 t).const_mul (137 / 144 : ℝ)
  have h4 := (hasDerivAt_pow 4 t).const_mul (47 / 576 : ℝ)
  have h5 := (hasDerivAt_pow 5 t).const_mul (1 / 360 : ℝ)
  exact ((((h1.fun_sub h2).fun_add h3).fun_sub h4).fun_add h5).congr_deriv
    (by unfold Q; norm_num <;> ring)

lemma f1_bounds {s : ℝ} (hs : 2 < s) : 0 ≤ bjsF306 1 (s - 1) ∧ bjsF306 1 (s - 1) ≤ g s := by
  rw [f1_eq]
  unfold g
  split_ifs with h1 h2 h2
  · have hp : 0 < s - 1 := by linarith
    constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_iff₀ hp]
      nlinarith [mul_nonneg (sq_nonneg (4 - s)) (by linarith : (0 : ℝ) ≤ s - 2)]
  · exfalso; linarith
  · exfalso; linarith
  · exact ⟨le_refl 0, le_refl 0⟩

lemma g_integrableOn (u : ℝ) : IntegrableOn g (Ioi u) := by
  have h1 : IntegrableOn g (Icc u 4) := by
    have : IntegrableOn (fun s : ℝ => (20 - 9 * s + s ^ 2) / 3) (Icc u 4) :=
      (by fun_prop : Continuous fun s : ℝ => (20 - 9 * s + s ^ 2) / 3).integrableOn_Icc
    refine this.congr_fun (fun s hs => ?_) measurableSet_Icc
    simp [g, hs.2]
  have h2 : IntegrableOn g (Ioi 4) := by
    refine (integrableOn_zero).congr_fun (fun s hs => ?_) measurableSet_Ioi
    simp [g, not_le.2 (mem_Ioi.1 hs)]
  refine (h1.union h2).mono_set (fun s hs => ?_)
  rcases le_or_gt s 4 with hs4 | hs4
  · exact Or.inl ⟨le_of_lt hs, hs4⟩
  · exact Or.inr hs4

lemma h_integrableOn : IntegrableOn h (Ioi 3) := by
  have h1 : IntegrableOn h (Icc 3 5) := by
    have : IntegrableOn (fun t : ℝ => Q (t - 1) * (7 - t) / 8) (Icc 3 5) :=
      (by unfold Q; fun_prop : Continuous fun t : ℝ => Q (t - 1) * (7 - t) / 8).integrableOn_Icc
    refine this.congr_fun (fun t ht => ?_) measurableSet_Icc
    simp [h, ht.2]
  have h2 : IntegrableOn h (Ioi 5) := by
    refine (integrableOn_zero).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp [h, not_le.2 (mem_Ioi.1 ht)]
  refine (h1.union h2).mono_set (fun t ht => ?_)
  rcases le_or_gt t 5 with ht5 | ht5
  · exact Or.inl ⟨le_of_lt ht, ht5⟩
  · exact Or.inr ht5

lemma disj_Ioc_Ioi (a b : ℝ) : Disjoint (Ioc a b) (Ioi b) :=
  Set.disjoint_left.2 (fun _ hx1 hx2 => absurd hx1.2 (not_le.2 hx2))

lemma g_integral {u : ℝ} (hu : u ≤ 4) : ∫ s in Ioi u, g s = Q u := by
  have hi := g_integrableOn u
  rw [← Ioc_union_Ioi_eq_Ioi hu, setIntegral_union (disj_Ioc_Ioi u 4) measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hu))]
  have z : ∫ s in Ioi (4 : ℝ), g s = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun s hs => by simp [g, not_le.2 (mem_Ioi.1 hs)])
  have c : ∫ s in Ioc u 4, g s = ∫ s in Ioc u 4, (20 - 9 * s + s ^ 2) / 3 :=
    setIntegral_congr_fun measurableSet_Ioc (fun s hs => by simp [g, hs.2])
  rw [z, add_zero, c, ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hFg s)
      ((by fun_prop : Continuous fun s : ℝ => (20 - 9 * s + s ^ 2) / 3).intervalIntegrable _ _)]
  unfold Fg Q
  ring

lemma h_integral : ∫ t in Ioi (3 : ℝ), h t = 71 / 180 := by
  have hi := h_integrableOn
  have h35 : (3 : ℝ) ≤ 5 := by norm_num
  rw [← Ioc_union_Ioi_eq_Ioi h35, setIntegral_union (disj_Ioc_Ioi 3 5) measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi h35))]
  have z : ∫ t in Ioi (5 : ℝ), h t = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun t ht => by simp [h, not_le.2 (mem_Ioi.1 ht)])
  have c : ∫ t in Ioc (3 : ℝ) 5, h t = ∫ t in Ioc (3 : ℝ) 5, Q (t - 1) * (7 - t) / 8 :=
    setIntegral_congr_fun measurableSet_Ioc (fun t ht => by simp [h, ht.2])
  rw [z, add_zero, c, ← intervalIntegral.integral_of_le h35,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hA t)
      ((by unfold Q; fun_prop : Continuous fun t : ℝ => Q (t - 1) * (7 - t) / 8).intervalIntegrable _ _)]
  unfold A
  norm_num

/-- Inner integral `I(u) = ∫_{t>u} f₁(t-1)`. -/
lemma I_nonneg {u : ℝ} (hu : 2 ≤ u) : 0 ≤ ∫ t in Ioi u, bjsF306 1 (t - 1) :=
  setIntegral_nonneg measurableSet_Ioi (fun t ht => (f1_bounds (by linarith [mem_Ioi.1 ht])).1)

lemma I_le {u : ℝ} (hu : 2 ≤ u) (hu4 : u ≤ 4) : ∫ t in Ioi u, bjsF306 1 (t - 1) ≤ Q u := by
  rw [← g_integral hu4]
  refine integral_mono_of_nonneg ?_ (g_integrableOn u) ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall
      (fun t ht => (f1_bounds (by linarith [mem_Ioi.1 ht])).1))
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall
      (fun t ht => (f1_bounds (by linarith [mem_Ioi.1 ht])).2))

lemma I_zero {u : ℝ} (hu4 : 4 ≤ u) : ∫ t in Ioi u, bjsF306 1 (t - 1) = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero (fun t ht => by
    rw [f1_eq, if_neg (by linarith [mem_Ioi.1 ht])])

lemma f2_bounds {t : ℝ} (ht : 3 < t) : 0 ≤ bjsF306 2 (t - 1) ∧ bjsF306 2 (t - 1) ≤ h t := by
  rw [f2_eq]
  have hu : 2 ≤ t - 1 := by linarith
  have hpos : 0 < t - 1 := by linarith
  have hI := I_nonneg hu
  refine ⟨div_nonneg hI hpos.le, ?_⟩
  unfold h
  split_ifs with ht5
  · have hu4 : t - 1 ≤ 4 := by linarith
    have hIQ := I_le hu hu4
    have hQ : 0 ≤ Q (t - 1) := hI.trans hIQ
    rw [div_le_iff₀ hpos]
    have hprod : 0 ≤ (t - 3) * (5 - t) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg hQ hprod]
  · rw [I_zero (by linarith), zero_div]

theorem cex_f3_le_1124 : bjsF306 3 1 ≤ 2 / 5 := by
  rw [f3_eq]
  have : ∫ t in Ioi (3 : ℝ), bjsF306 2 (t - 1) ≤ ∫ t in Ioi (3 : ℝ), h t := by
    refine integral_mono_of_nonneg ?_ h_integrableOn ?_
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall
        (fun t ht => (f2_bounds (mem_Ioi.1 ht)).1))
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall
        (fun t ht => (f2_bounds (mem_Ioi.1 ht)).2))
  rw [h_integral] at this
  linarith

end

end Sol_LL_Refute1124Lemma11Step

open LL_Refute1124Lemma11Step in
theorem solution : bjsF306 3 1 ≤ 2 / 5 := Sol_LL_Refute1124Lemma11Step.cex_f3_le_1124
