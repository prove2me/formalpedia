-- Prove2me | solution 1 for PerishableInventory.fixed_block_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-11-25T04:48:39.625507+00:00
-- url     : https://prove2.me/submissions/98320c4c-00f6-4e9f-b9d5-edcb4a9c2704

import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Definitions.hex_72.hex_da.Def_perishable_inventory_calibration
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion
import Theorems.hex_db.hex_41.Thm_PerishableInventory_base_stock_average_cost
import Theorems.hex_1c.hex_b0.Thm_PerishableInventory_newsvendor_lower_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

namespace OneLevelAux

lemma packing_set_finite (m n : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) :
    {x : ℝ | ∃ J ∈ windowCollections m n, x = ∑ i ∈ J, windowSurplus m d y i}.Finite := by
  apply Set.Finite.subset (((Finset.range n).powerset.finite_toSet).image
    (fun J => ∑ i ∈ J, windowSurplus m d y i))
  rintro x ⟨J, hJ, rfl⟩
  refine ⟨J, Finset.mem_coe.2 (Finset.mem_powerset.2 ?_), rfl⟩
  intro i hi
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  have := hJ'.1 i hi
  rw [Finset.mem_range]
  omega

lemma empty_mem (m n : ℕ) : (∅ : Finset ℕ) ∈ windowCollections m n := by
  show (∀ i ∈ (∅ : Finset ℕ), i + m ≤ n) ∧
    ∀ i ∈ (∅ : Finset ℕ), ∀ j ∈ (∅ : Finset ℕ), i < j → i + m ≤ j
  simp

lemma le_packing {m n : ℕ} (hm : 1 ≤ m) (d y : ℕ → ℝ) {J : Finset ℕ}
    (hJ : J ∈ windowCollections m n) :
    ∑ i ∈ J, windowSurplus m d y i ≤ packing m n d y :=
  le_csSup (packing_set_finite m n hm d y).bddAbove ⟨J, hJ, rfl⟩

lemma packing_attained (m n : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) :
    ∃ J ∈ windowCollections m n, packing m n d y = ∑ i ∈ J, windowSurplus m d y i := by
  have hne : {x : ℝ | ∃ J ∈ windowCollections m n, x = ∑ i ∈ J, windowSurplus m d y i}.Nonempty :=
    ⟨0, ∅, empty_mem m n, by simp⟩
  exact hne.csSup_mem (packing_set_finite m n hm d y)

lemma pack_nonneg {m : ℕ} (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    0 ≤ packing m n d (fun _ => s) := by
  have := le_packing hm d (fun _ => s) (empty_mem m n)
  simpa using this

lemma pack_upper {m : ℕ} (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    packing m n d (fun _ => s) ≤
      ∑ i ∈ Finset.range n, max 0 (windowSurplus m d (fun _ => s) i) := by
  obtain ⟨J, hJ, e⟩ := packing_attained m n hm d (fun _ => s)
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  have hsub : J ⊆ Finset.range n := fun i hi =>
    Finset.mem_range.2 (by have := hJ'.1 i hi; omega)
  rw [e]
  calc ∑ i ∈ J, windowSurplus m d (fun _ => s) i
      ≤ ∑ i ∈ J, max 0 (windowSurplus m d (fun _ => s) i) :=
        Finset.sum_le_sum fun i _ => le_max_right _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => le_max_left _ _

lemma pack_meas {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} {M : MeasurableSpace Ω} (D : ℕ → Ω → ℝ)
    (hD : ∀ k, Measurable[M] (D k)) (s : ℝ) :
    ∀ n, Measurable[M] (fun ω => packing m n (fun k => D k ω) (fun _ => s)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n m with hn | hn
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun _ => 0 := by
        funext ω; exact (packing_recursion m hm (fun k => D k ω)).1 _ n hn
      rw [e]; exact measurable_const
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun ω =>
          max (packing m (n - 1) (fun k => D k ω) (fun _ => s))
            (packing m (n - m) (fun k => D k ω) (fun _ => s) +
              (s - ∑ j ∈ Finset.range m, D (n - m + j) ω)) := by
        funext ω; exact (packing_recursion m hm (fun k => D k ω)).2.1 _ n hn
      rw [e]
      exact (ih (n - 1) (by omega)).max ((ih (n - m) (by omega)).add
        (measurable_const.sub (Finset.measurable_sum _ fun j _ => hD _)))

lemma pack_integrable {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (D : ℕ → Ω → ℝ) (hD : ∀ k, Measurable (D k))
    (hDint : ∀ k, Integrable (D k) P) (s : ℝ) (n : ℕ) :
    Integrable (fun ω => packing m n (fun k => D k ω) (fun _ => s)) P := by
  refine Integrable.mono'
    (g := fun ω => ∑ i ∈ Finset.range n, (|s| + ∑ j ∈ Finset.range m, |D (i + j) ω|)) ?_
    (pack_meas hm D hD s n).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  · exact integrable_finsetSum _ fun i _ =>
      (integrable_const _).add (integrable_finsetSum _ fun j _ => (hDint _).abs)
  · rw [Real.norm_eq_abs, abs_of_nonneg (pack_nonneg hm _ s n)]
    refine (pack_upper hm _ s n).trans (Finset.sum_le_sum fun i _ => ?_)
    apply max_le (by positivity)
    simp only [windowSurplus]
    have h1 := Finset.abs_sum_le_sum_abs (fun j => D (i + j) ω) (Finset.range m)
    linarith [le_abs_self s, neg_le_abs (∑ j ∈ Finset.range m, D (i + j) ω)]

/-- Packing on n periods only looks at the first n demands. -/
lemma surplus_congr {m n : ℕ} {d d' : ℕ → ℝ} (y : ℕ → ℝ) (h : ∀ k < n, d k = d' k)
    {i : ℕ} (hi : i + m ≤ n) : windowSurplus m d y i = windowSurplus m d' y i := by
  simp only [windowSurplus]
  congr 1
  exact Finset.sum_congr rfl fun j hj => h _ (by rw [Finset.mem_range] at hj; omega)

lemma packing_congr (m n : ℕ) {d d' : ℕ → ℝ} (y : ℕ → ℝ) (h : ∀ k < n, d k = d' k) :
    packing m n d y = packing m n d' y := by
  have key : ∀ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m d y i = ∑ i ∈ J, windowSurplus m d' y i := by
    intro J hJ
    have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
    exact Finset.sum_congr rfl fun i hi => surplus_congr y h (hJ'.1 i hi)
  unfold packing
  congr 1
  ext x
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, key J hJ⟩
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, (key J hJ).symm⟩

/-- The demand path of a block of L periods read backward. -/
def rev (L : ℕ) (d : ℕ → ℝ) : ℕ → ℝ := fun k => d (L - 1 - k)

lemma reflect_mem {m n : ℕ} {J : Finset ℕ} (hJ : J ∈ windowCollections m n) :
    J.image (fun i => n - m - i) ∈ windowCollections m n := by
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  show (∀ i ∈ J.image (fun i => n - m - i), i + m ≤ n) ∧
    ∀ i ∈ J.image (fun i => n - m - i), ∀ j ∈ J.image (fun i => n - m - i), i < j → i + m ≤ j
  constructor
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
    have := hJ'.1 a ha
    omega
  · intro i hi j hj hij
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
    have h1 := hJ'.1 a ha
    have h2 := hJ'.1 b hb
    have hba : b < a := by omega
    have := hJ'.2 b hb a ha hba
    omega

lemma reflect_sum {m n : ℕ} (d : ℕ → ℝ) (s : ℝ) {J : Finset ℕ}
    (hJ : J ∈ windowCollections m n) :
    ∑ i ∈ J.image (fun i => n - m - i), windowSurplus m d (fun _ => s) i =
      ∑ i ∈ J, windowSurplus m (rev n d) (fun _ => s) i := by
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := hJ'.1 i hi
    simp only [windowSurplus]
    congr 1
    rw [← Finset.sum_range_reflect (fun j => rev n d (i + j)) m]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    show d (n - m - i + j) = d (n - 1 - (i + (m - 1 - j)))
    congr 1
    omega
  · intro a ha b hb hab
    have h1 := hJ'.1 a ha
    have h2 := hJ'.1 b hb
    simp only at hab
    omega

/-- Packing a block forward or backward gives the same value. -/
lemma packing_reverse (m n : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) :
    packing m n (rev n d) (fun _ => s) = packing m n d (fun _ => s) := by
  apply le_antisymm
  · obtain ⟨J, hJ, e⟩ := packing_attained m n hm (rev n d) (fun _ => s)
    rw [e, ← reflect_sum d s hJ]
    exact le_packing hm d _ (reflect_mem hJ)
  · obtain ⟨J, hJ, e⟩ := packing_attained m n hm d (fun _ => s)
    have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
    have h1 := reflect_sum (rev n d) s hJ
    have h2 : ∑ i ∈ J, windowSurplus m (rev n (rev n d)) (fun _ => s) i =
        ∑ i ∈ J, windowSurplus m d (fun _ => s) i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      refine surplus_congr _ (fun k hk => ?_) (hJ'.1 i hi)
      show d (n - 1 - (n - 1 - k)) = d k
      congr 1
      omega
    rw [e, ← h2, ← h1]
    exact le_packing hm _ _ (reflect_mem hJ)

/-- R_t: the gain from admitting a window that starts at t, computed backward from the end
of a block of L periods. -/
noncomputable def gain (m L : ℕ) (d : ℕ → ℝ) (s : ℝ) (t : ℕ) : ℝ :=
  packing m (L - t) (rev L d) (fun _ => s) - packing m (L - (t + 1)) (rev L d) (fun _ => s)

lemma gain_nonneg (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (t : ℕ) :
    0 ≤ gain m L d s t := by
  unfold gain
  rcases Nat.lt_or_ge (L - t) m with h | h
  · rw [(packing_recursion m hm (rev L d)).1 _ (L - t) h,
      (packing_recursion m hm (rev L d)).1 _ (L - (t + 1)) (by omega)]
    simp
  · have e := (packing_recursion m hm (rev L d)).2.1 (fun _ => s) (L - t) h
    have e2 : L - t - 1 = L - (t + 1) := by omega
    rw [e2] at e
    rw [e]
    linarith [le_max_left (packing m (L - (t + 1)) (rev L d) (fun _ => s))
      (packing m (L - t - m) (rev L d) (fun _ => s) +
        windowSurplus m (rev L d) (fun _ => s) (L - t - m))]

/-- A positive gain at t comes from a complete window starting at t, and the gains over
that window add up to its surplus. -/
lemma gain_window (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (t : ℕ)
    (hpos : 0 < gain m L d s t) :
    t + m ≤ L ∧ ∑ j ∈ Finset.range m, gain m L d s (t + j) =
      s - ∑ j ∈ Finset.range m, d (t + j) := by
  have hlt : m ≤ L - t := by
    by_contra hcon
    rw [not_le] at hcon
    have h0 : gain m L d s t = 0 := by
      unfold gain
      rw [(packing_recursion m hm (rev L d)).1 _ (L - t) hcon,
        (packing_recursion m hm (rev L d)).1 _ (L - (t + 1)) (by omega), sub_zero]
    linarith
  refine ⟨by omega, ?_⟩
  have e := (packing_recursion m hm (rev L d)).2.1 (fun _ => s) (L - t) hlt
  have e2 : L - t - 1 = L - (t + 1) := by omega
  rw [e2] at e
  have hgt : packing m (L - (t + 1)) (rev L d) (fun _ => s) <
      packing m (L - t) (rev L d) (fun _ => s) := by
    have h0 : 0 < packing m (L - t) (rev L d) (fun _ => s) -
        packing m (L - (t + 1)) (rev L d) (fun _ => s) := hpos
    linarith
  have e3 : packing m (L - t) (rev L d) (fun _ => s) =
      packing m (L - t - m) (rev L d) (fun _ => s) +
        windowSurplus m (rev L d) (fun _ => s) (L - t - m) := by
    rw [e] at hgt ⊢
    rcases le_total (packing m (L - (t + 1)) (rev L d) (fun _ => s))
        (packing m (L - t - m) (rev L d) (fun _ => s) +
          windowSurplus m (rev L d) (fun _ => s) (L - t - m)) with h | h
    · exact max_eq_right h
    · exfalso
      rw [max_eq_left h] at hgt
      exact lt_irrefl _ hgt
  have htel : ∑ j ∈ Finset.range m, gain m L d s (t + j) =
      packing m (L - t) (rev L d) (fun _ => s) - packing m (L - (t + m)) (rev L d) (fun _ => s) := by
    have h1 := Finset.sum_range_sub' (fun j => packing m (L - (t + j)) (rev L d) (fun _ => s)) m
    simp only [add_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [gain, Nat.add_assoc]
  have e5 : ∑ j ∈ Finset.range m, rev L d (L - t - m + j) = ∑ j ∈ Finset.range m, d (t + j) := by
    rw [← Finset.sum_range_reflect (fun j => d (t + j)) m]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    show d (L - 1 - (L - t - m + j)) = d (t + (m - 1 - j))
    congr 1
    omega
  rw [htel, e3]
  have e4 : L - (t + m) = L - t - m := by omega
  rw [e4]
  simp only [windowSurplus]
  rw [e5]
  ring

/-- The gains of a block add up to its packing value. -/
lemma gain_sum (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) :
    ∑ t ∈ Finset.range L, gain m L d s t = packing m L d (fun _ => s) := by
  have h1 := Finset.sum_range_sub' (fun t => packing m (L - t) (rev L d) (fun _ => s)) L
  simp only [Nat.sub_zero, Nat.sub_self] at h1
  unfold gain
  rw [h1, (packing_recursion m hm (rev L d)).1 (fun _ => s) 0 (by omega), sub_zero,
    packing_reverse m L hm d s]

/-- The gain at t only depends on demand from t on. -/
lemma gain_future (m L : ℕ) (d : ℕ → ℝ) (s : ℝ) (t : ℕ) :
    gain m L d s t = packing m (L - t) (fun k => d (t + (L - 1 - t - k))) (fun _ => s) -
      packing m (L - (t + 1)) (fun k => d (t + (L - 1 - t - k))) (fun _ => s) := by
  unfold gain
  congr 1
  · exact packing_congr m _ _ fun k hk => by
      show d (L - 1 - k) = d (t + (L - 1 - t - k))
      congr 1
      omega
  · exact packing_congr m _ _ fun k hk => by
      show d (L - 1 - k) = d (t + (L - 1 - t - k))
      congr 1
      omega

noncomputable def ind (s y : ℝ) : ℝ := if s ≤ y then 1 else 0

lemma measurable_ind (s : ℝ) : Measurable (ind s) := by
  show Measurable (fun y : ℝ => if s ≤ y then (1 : ℝ) else 0)
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Greedy covering: on dates with stock at least s, positive gains are paid for by expiry. -/
lemma greedy (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (Y E : ℕ → ℝ)
    (hE : ∀ t, 0 ≤ E t)
    (hwin : ∀ t, t + m ≤ L →
      Y t - ∑ j ∈ Finset.range m, d (t + j) ≤ ∑ j ∈ Finset.range m, E (t + j)) :
    ∀ a, ∑ t ∈ Finset.Ico a L, ind s (Y t) * gain m L d s t ≤ ∑ t ∈ Finset.Ico a L, E t := by
  suffices H : ∀ k a, L - a ≤ k →
      ∑ t ∈ Finset.Ico a L, ind s (Y t) * gain m L d s t ≤ ∑ t ∈ Finset.Ico a L, E t from
    fun a => H _ a le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a ha
    rcases le_or_gt L a with haL | haL
    · rw [Finset.Ico_eq_empty_of_le haL]
      simp
    · by_cases hc : s ≤ Y a ∧ 0 < gain m L d s a
      · obtain ⟨htm, hsum⟩ := gain_window m L hm d s a hc.2
        have h1 : a ≤ a + m := by omega
        rw [← Finset.sum_Ico_consecutive _ h1 htm, ← Finset.sum_Ico_consecutive _ h1 htm]
        have hA : ∑ t ∈ Finset.Ico a (a + m), ind s (Y t) * gain m L d s t ≤
            ∑ t ∈ Finset.Ico a (a + m), gain m L d s t :=
          Finset.sum_le_sum fun t _ => by
            have := gain_nonneg m L hm d s t
            unfold ind
            split_ifs
            · rw [one_mul]
            · rw [zero_mul]; exact this
        have hB : ∑ t ∈ Finset.Ico a (a + m), gain m L d s t =
            s - ∑ j ∈ Finset.range m, d (a + j) := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
          exact hsum
        have hC : ∑ t ∈ Finset.Ico a (a + m), E t = ∑ j ∈ Finset.range m, E (a + j) := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        have hW := hwin a htm
        have hrest := ih (L - (a + m)) (by omega) (a + m) le_rfl
        rw [hC]
        linarith [hc.1]
      · have hskip : ind s (Y a) * gain m L d s a ≤ E a := by
          unfold ind
          split_ifs with hYa
          · have h0 : gain m L d s a = 0 := by
              rcases (gain_nonneg m L hm d s a).lt_or_eq with h | h
              · exact absurd ⟨hYa, h⟩ hc
              · exact h.symm
            rw [h0, mul_zero]; exact hE a
          · rw [zero_mul]; exact hE a
        rw [Finset.sum_eq_sum_Ico_succ_bot haL, Finset.sum_eq_sum_Ico_succ_bot haL]
        have hrest := ih (L - (a + 1)) (by omega) (a + 1) le_rfl
        linarith

lemma postOrder_nonneg {m : ℕ} {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) (r : ℝ) (k : ℕ) :
    0 ≤ postOrder m x r k := by
  by_cases hk : k = m - 1
  · simp only [postOrder, if_pos hk]
    exact add_nonneg (hx k) (le_max_left _ _)
  · simp only [postOrder, if_neg hk]
    exact hx k

lemma leftover_nonneg {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) (dd : ℝ) (k : ℕ) :
    0 ≤ leftover v dd k :=
  le_min (hv k) (le_max_left _ _)

lemma postOrder_of_ne {m : ℕ} (x : ℕ → ℝ) (r : ℝ) {k : ℕ} (hk : k ≠ m - 1) :
    postOrder m x r k = x k := by
  simp only [postOrder, if_neg hk]

lemma ageStock_of_lt {m : ℕ} (v : ℕ → ℝ) (dd : ℝ) {k : ℕ} (hk : k + 1 < m) :
    ageStock m v dd k = leftover v dd (k + 1) := by
  simp only [ageStock, if_pos hk]

/-- Units left in the oldest buckets after FIFO service. -/
lemma sum_leftover {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) {dd : ℝ} (hd : 0 ≤ dd) (K : ℕ) :
    ∑ k ∈ Finset.range K, leftover v dd k = max 0 (∑ k ∈ Finset.range K, v k - dd) := by
  induction K with
  | zero => simp [hd]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [leftover, Finset.sum_range_succ]
    have hvK := hv K
    rcases le_or_gt dd (∑ k ∈ Finset.range K, v k) with h1 | h1
    · rw [max_eq_right (by linarith : (0 : ℝ) ≤ ∑ k ∈ Finset.range K, v k - dd),
        max_eq_right (by linarith : (0 : ℝ) ≤ ∑ k ∈ Finset.range K, v k + v K - dd),
        min_eq_left (by linarith : v K ≤ ∑ k ∈ Finset.range K, v k + v K - dd)]
      ring
    · rcases le_or_gt dd (∑ k ∈ Finset.range K, v k + v K) with h2 | h2
      · rw [max_eq_left (by linarith : ∑ k ∈ Finset.range K, v k - dd ≤ 0),
          max_eq_right (by linarith : (0 : ℝ) ≤ ∑ k ∈ Finset.range K, v k + v K - dd),
          min_eq_right (by linarith : ∑ k ∈ Finset.range K, v k + v K - dd ≤ v K)]
        ring
      · rw [max_eq_left (by linarith : ∑ k ∈ Finset.range K, v k - dd ≤ 0),
          max_eq_left (by linarith : ∑ k ∈ Finset.range K, v k + v K - dd ≤ 0),
          min_eq_right hvK]
        ring

/-- The units on hand after ordering in a period that do not sell during their lifetime
window expire inside it. -/
lemma window_core (m : ℕ) (x : ℕ → ℕ → ℝ) (y d : ℕ → ℝ)
    (hx : ∀ i k, 0 ≤ x i k) (hd : ∀ i, 0 ≤ d i)
    (hdyn : ∀ i, x (i + 1) = ageStock m (postOrder m (x i) (y i)) (d i)) :
    ∑ k ∈ Finset.range m, postOrder m (x 0) (y 0) k - ∑ i ∈ Finset.range m, d i ≤
      ∑ i ∈ Finset.range m, leftover (postOrder m (x i) (y i)) (d i) 0 := by
  have hstep : ∀ i, i < m →
      ∑ k ∈ Finset.range (m - i), postOrder m (x i) (y i) k - d i ≤
        leftover (postOrder m (x i) (y i)) (d i) 0 +
          ∑ k ∈ Finset.range (m - (i + 1)), postOrder m (x (i + 1)) (y (i + 1)) k := by
    intro i hi
    obtain ⟨n, hn⟩ : ∃ n, m - i = n + 1 := ⟨m - i - 1, by omega⟩
    have hn' : m - (i + 1) = n := by omega
    rw [hn, hn', hdyn i]
    have e : ∑ k ∈ Finset.range n,
        postOrder m (ageStock m (postOrder m (x i) (y i)) (d i)) (y (i + 1)) k =
          ∑ k ∈ Finset.range n, leftover (postOrder m (x i) (y i)) (d i) (k + 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [postOrder_of_ne _ _ (show k ≠ m - 1 by omega),
        ageStock_of_lt _ _ (show k + 1 < m by omega)]
    rw [e]
    have hsum := sum_leftover (postOrder_nonneg (m := m) (hx i) (y i)) (hd i) (n + 1)
    rw [Finset.sum_range_succ'] at hsum
    have hmax := le_max_right 0 (∑ k ∈ Finset.range (n + 1), postOrder m (x i) (y i) k - d i)
    linarith
  have hind : ∀ n, n ≤ m →
      ∑ k ∈ Finset.range m, postOrder m (x 0) (y 0) k - ∑ i ∈ Finset.range n, d i ≤
        ∑ i ∈ Finset.range n, leftover (postOrder m (x i) (y i)) (d i) 0 +
          ∑ k ∈ Finset.range (m - n), postOrder m (x n) (y n) k := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hstep n (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have h := hind m le_rfl
  simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero] at h
  exact h

lemma meas_postOrder {Ω : Type*} {M : MeasurableSpace Ω} (m : ℕ) {X : Ω → ℕ → ℝ} {r : Ω → ℝ}
    (hX : ∀ j, Measurable[M] (fun ω => X ω j)) (hr : Measurable[M] r) (k : ℕ) :
    Measurable[M] (fun ω => postOrder m (X ω) (r ω) k) := by
  by_cases hk : k = m - 1
  · simp only [postOrder, if_pos hk]
    exact (hX k).add (measurable_const.max
      (hr.sub (Finset.measurable_sum (Finset.range m) (fun j _ => hX j))))
  · simp only [postOrder, if_neg hk]
    exact hX k

lemma meas_leftover {Ω : Type*} {M : MeasurableSpace Ω} {V : Ω → ℕ → ℝ} {D : Ω → ℝ}
    (hV : ∀ j, Measurable[M] (fun ω => V ω j)) (hD : Measurable[M] D) (k : ℕ) :
    Measurable[M] (fun ω => leftover (V ω) (D ω) k) := by
  simp only [leftover]
  exact (hV k).min (measurable_const.max
    ((Finset.measurable_sum (Finset.range (k + 1)) (fun j _ => hV j)).sub hD))

lemma preInv_nonneg (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, 0 ≤ preInv m d y t k := by
  intro t
  induction t with
  | zero => intro k; simp [preInv]
  | succ t ih =>
    intro k
    by_cases hk : k + 1 < m
    · simp only [preInv, ageStock, if_pos hk]
      exact leftover_nonneg (postOrder_nonneg ih _) _ _
    · simp only [preInv, ageStock, if_neg hk]
      exact le_refl 0

lemma stock_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ stockAfterOrder m d y t :=
  Finset.sum_nonneg fun k _ => postOrder_nonneg (preInv_nonneg m d y t) _ k

lemma expiry_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ expiry m d y t :=
  leftover_nonneg (postOrder_nonneg (preInv_nonneg m d y t) _) _ _

lemma meas_preInv {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (m : ℕ) :
    ∀ t k, Measurable[S.𝓕 t]
      (fun ω => preInv m (fun j => S.D j ω) (fun j => π.y j ω) t k) := by
  intro t
  induction t with
  | zero =>
    intro k
    simp only [preInv]
    exact measurable_const
  | succ t ih =>
    intro k
    have hle : S.𝓕 t ≤ S.𝓕 (t + 1) := S.𝓕.mono (Nat.le_succ t)
    by_cases hk : k + 1 < m
    · simp only [preInv, ageStock, if_pos hk]
      have hX : ∀ i, Measurable[S.𝓕 (t + 1)]
          (fun ω => preInv m (fun j => S.D j ω) (fun j => π.y j ω) t i) :=
        fun i => (ih i).mono hle le_rfl
      have hy : Measurable[S.𝓕 (t + 1)] (fun ω => π.y t ω) := (π.adapted t).mono hle le_rfl
      have hV : ∀ j, Measurable[S.𝓕 (t + 1)] (fun ω =>
          postOrder m (preInv m (fun j => S.D j ω) (fun j => π.y j ω) t) (π.y t ω) j) :=
        fun j => meas_postOrder m hX hy j
      exact meas_leftover hV (S.meas t) (k + 1)
    · simp only [preInv, ageStock, if_neg hk]
      exact measurable_const

lemma meas_stock {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (m t : ℕ) :
    Measurable[S.𝓕 t]
      (fun ω => stockAfterOrder m (fun j => S.D j ω) (fun j => π.y j ω) t) := by
  simp only [stockAfterOrder, postInv]
  exact Finset.measurable_sum (Finset.range m)
    (fun k _ => meas_postOrder m (meas_preInv S π m t) (π.adapted t) k)

lemma demand_meas {μ : Measure ℝ} (S : DemandEnv μ) (k : ℕ) : Measurable (S.D k) :=
  (S.meas k).mono (S.𝓕.le (k + 1)) le_rfl

lemma demand_iIndep {μ : Measure ℝ} (S : DemandEnv μ) : iIndepFun S.D S.P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro sets _; simp
  | insert n s hlt ih =>
    intro sets hsets
    have hns : n ∉ s := fun hn => lt_irrefl n (hlt n hn)
    rw [Finset.set_biInter_insert, Finset.prod_insert hns]
    have hB : MeasurableSet[S.𝓕 n] (⋂ i ∈ s, S.D i ⁻¹' sets i) := by
      refine Finset.measurableSet_biInter s fun i hi => ?_
      have hi' := hlt i hi
      exact ((S.meas i).mono (S.𝓕.mono (show i + 1 ≤ n by omega)) le_rfl)
        (hsets i (Finset.mem_insert_of_mem hi))
    have hA : MeasurableSet[MeasurableSpace.comap (S.D n) inferInstance] (S.D n ⁻¹' sets n) :=
      MeasurableSpace.measurableSet_comap.2 ⟨sets n, hsets n (Finset.mem_insert_self n s), rfl⟩
    rw [(Indep_iff _ _ _).1 (S.indep n) _ _ hA hB,
      ih (fun i hi => hsets i (Finset.mem_insert_of_mem hi))]

lemma demand_law_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k : ℕ) :
    S.P.map (fun ω (t : ℕ) => S.D (t + k) ω) = Measure.infinitePi (fun _ : ℕ => μ) := by
  have hind : iIndepFun (fun t => S.D (t + k)) S.P :=
    (demand_iIndep S).precomp (g := fun t => t + k) (fun a b hab => by simpa using hab)
  refine (hind.map_fun_eq_infinitePi_map (fun t => demand_meas S (t + k))).trans ?_
  congr 1
  funext t
  exact S.law (t + k)

lemma demand_ae_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  rw [ae_iff]
  have e : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω
    simp
  rw [e, ← Measure.map_apply (demand_meas S t) measurableSet_Iio, S.law t, hμ]

/-- Demand from period i on, prefixed by a variable known at period i. -/
noncomputable def augSeq {μ : Measure ℝ} (S : DemandEnv μ) (i : ℕ) (Y : S.Ω → ℝ) :
    ℕ → S.Ω → ℝ
  | 0 => Y
  | k + 1 => S.D (i + k)

lemma augSeq_iIndep {μ : Measure ℝ} (S : DemandEnv μ) (i : ℕ) (Y : S.Ω → ℝ)
    (hY : Measurable[S.𝓕 i] Y) : iIndepFun (augSeq S i Y) S.P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro sets _; simp
  | insert n s hlt ih =>
    intro sets hsets
    have hns : n ∉ s := fun hn => lt_irrefl n (hlt n hn)
    rw [Finset.set_biInter_insert, Finset.prod_insert hns]
    cases n with
    | zero =>
      have hs : s = ∅ :=
        Finset.eq_empty_of_forall_notMem fun x hx => absurd (hlt x hx) (Nat.not_lt_zero x)
      subst hs
      simp
    | succ k =>
      have hB : MeasurableSet[S.𝓕 (i + k)] (⋂ j ∈ s, augSeq S i Y j ⁻¹' sets j) := by
        refine Finset.measurableSet_biInter s fun j hj => ?_
        have hj' := hlt j hj
        have hmj : Measurable[S.𝓕 (i + k)] (augSeq S i Y j) := by
          cases j with
          | zero => exact hY.mono (S.𝓕.mono (by omega)) le_rfl
          | succ l => exact (S.meas (i + l)).mono (S.𝓕.mono (by omega)) le_rfl
        exact hmj (hsets j (Finset.mem_insert_of_mem hj))
      have hA : MeasurableSet[MeasurableSpace.comap (S.D (i + k)) inferInstance]
          (augSeq S i Y (k + 1) ⁻¹' sets (k + 1)) :=
        MeasurableSpace.measurableSet_comap.2
          ⟨sets (k + 1), hsets (k + 1) (Finset.mem_insert_self _ s), rfl⟩
      rw [(Indep_iff _ _ _).1 (S.indep (i + k)) _ _ hA hB,
        ih (fun j hj => hsets j (Finset.mem_insert_of_mem hj))]

noncomputable def lossAt (h p s x : ℝ) : ℝ := h * max 0 (s - x) + p * max 0 (x - s)

lemma lossAt_nonneg {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (s x : ℝ) : 0 ≤ lossAt h p s x :=
  add_nonneg (mul_nonneg hh (le_max_left _ _)) (mul_nonneg hp (le_max_left _ _))

lemma lossAt_meas2 (h p : ℝ) : Measurable (fun q : ℝ × ℝ => lossAt h p q.1 q.2) := by
  unfold lossAt
  fun_prop

lemma loss_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hint : Integrable id μ)
    {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (a : ℝ) :
    Integrable (fun x => h * max 0 (a - x) + p * max 0 (x - a)) μ := by
  have hm : Measurable (fun x : ℝ => h * max 0 (a - x) + p * max 0 (x - a)) := by
    fun_prop
  have hg : Integrable (fun x : ℝ => (h + p) * (|a| + |x|)) μ :=
    ((integrable_const |a|).add hint.abs).const_mul (h + p)
  refine Integrable.mono' hg hm.aestronglyMeasurable (ae_of_all _ (fun x => ?_))
  have h1 : max 0 (a - x) ≤ |a| + |x| :=
    max_le (by positivity) (by linarith [le_abs_self a, neg_le_abs x])
  have h2 : max 0 (x - a) ≤ |a| + |x| :=
    max_le (by positivity) (by linarith [le_abs_self x, neg_le_abs a])
  have hnn : 0 ≤ h * max 0 (a - x) + p * max 0 (x - a) := lossAt_nonneg hh hp a x
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  nlinarith [mul_le_mul_of_nonneg_left h1 hh, mul_le_mul_of_nonneg_left h2 hp]

lemma sub_ge_Iic {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (a z x : ℝ) :
    (a - z) * ((h + p) * (Set.Iic z).indicator 1 x - p) ≤
      (h * max 0 (a - x) + p * max 0 (x - a)) - (h * max 0 (z - x) + p * max 0 (x - z)) := by
  simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
  by_cases hx : x ≤ z
  · rw [if_pos hx, max_eq_right (by linarith : (0:ℝ) ≤ z - x),
      max_eq_left (by linarith : x - z ≤ 0)]
    rcases le_total x a with hxa | hxa
    · rw [max_eq_right (by linarith : (0:ℝ) ≤ a - x), max_eq_left (by linarith : x - a ≤ 0)]
      nlinarith
    · rw [max_eq_left (by linarith : a - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - a)]
      nlinarith [mul_nonneg (add_nonneg hh hp) (sub_nonneg.2 hxa)]
  · rw [if_neg hx]
    push_neg at hx
    rw [max_eq_left (by linarith : z - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - z)]
    rcases le_total x a with hxa | hxa
    · rw [max_eq_right (by linarith : (0:ℝ) ≤ a - x), max_eq_left (by linarith : x - a ≤ 0)]
      nlinarith [mul_nonneg (add_nonneg hh hp) (sub_nonneg.2 hxa)]
    · rw [max_eq_left (by linarith : a - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - a)]
      nlinarith

lemma sub_ge_Iio {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (a z x : ℝ) :
    (a - z) * ((h + p) * (Set.Iio z).indicator 1 x - p) ≤
      (h * max 0 (a - x) + p * max 0 (x - a)) - (h * max 0 (z - x) + p * max 0 (x - z)) := by
  simp only [Set.indicator_apply, Set.mem_Iio, Pi.one_apply]
  by_cases hx : x < z
  · rw [if_pos hx, max_eq_right (by linarith : (0:ℝ) ≤ z - x),
      max_eq_left (by linarith : x - z ≤ 0)]
    rcases le_total x a with hxa | hxa
    · rw [max_eq_right (by linarith : (0:ℝ) ≤ a - x), max_eq_left (by linarith : x - a ≤ 0)]
      nlinarith
    · rw [max_eq_left (by linarith : a - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - a)]
      nlinarith [mul_nonneg (add_nonneg hh hp) (sub_nonneg.2 hxa)]
  · rw [if_neg hx]
    push_neg at hx
    rw [max_eq_left (by linarith : z - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - z)]
    rcases le_total x a with hxa | hxa
    · rw [max_eq_right (by linarith : (0:ℝ) ≤ a - x), max_eq_left (by linarith : x - a ≤ 0)]
      nlinarith [mul_nonneg (add_nonneg hh hp) (sub_nonneg.2 hxa)]
    · rw [max_eq_left (by linarith : a - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - a)]
      nlinarith

lemma mismatch_sub_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (a z : ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (hpt : ∀ x, (a - z) * ((h + p) * s.indicator 1 x - p) ≤
      (h * max 0 (a - x) + p * max 0 (x - a)) - (h * max 0 (z - x) + p * max 0 (x - z))) :
    (a - z) * ((h + p) * μ.real s - p) ≤ mismatch μ h p a - mismatch μ h p z := by
  have hia := loss_integrable μ hint hh hp a
  have hiz := loss_integrable μ hint hh hp z
  have hI : Integrable (s.indicator (1 : ℝ → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hs
  have hL : Integrable (fun x => (a - z) * ((h + p) * s.indicator 1 x - p)) μ :=
    ((hI.const_mul (h + p)).sub (integrable_const p)).const_mul (a - z)
  have h2 : ∫ x, (a - z) * ((h + p) * s.indicator 1 x - p) ∂μ =
      (a - z) * ((h + p) * μ.real s - p) := by
    rw [integral_const_mul, integral_sub (hI.const_mul (h + p)) (integrable_const p),
      integral_const_mul, integral_indicator_one hs, integral_const]
    simp
  have h1' : ∫ x, (a - z) * ((h + p) * s.indicator 1 x - p) ∂μ ≤
      ∫ x, ((h * max 0 (a - x) + p * max 0 (x - a)) -
        (h * max 0 (z - x) + p * max 0 (x - z))) ∂μ :=
    integral_mono hL (hia.sub hiz) hpt
  calc (a - z) * ((h + p) * μ.real s - p)
      = ∫ x, (a - z) * ((h + p) * s.indicator 1 x - p) ∂μ := h2.symm
    _ ≤ ∫ x, ((h * max 0 (a - x) + p * max 0 (x - a)) -
        (h * max 0 (z - x) + p * max 0 (x - z))) ∂μ := h1'
    _ = mismatch μ h p a - mismatch μ h p z := integral_sub hia hiz

lemma nvTarget_spec (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    0 ≤ nvTarget μ h p ∧ p / (p + h) ≤ μ.real (Set.Iic (nvTarget μ h p)) ∧
      μ.real (Set.Iio (nvTarget μ h p)) ≤ p / (p + h) := by
  set q := p / (p + h) with hq
  have hq0 : 0 < q := div_pos hp (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  set A : Set ℝ := {y : ℝ | 0 ≤ y ∧ q ≤ (μ (Set.Iic y)).toReal} with hA
  have hz : nvTarget μ h p = sInf A := rfl
  have hcdf : ∀ y, (μ (Set.Iic y)).toReal = cdf μ y := fun y => by
    rw [cdf_eq_real, measureReal_def]
  have hAne : A.Nonempty := by
    have h1 : ∀ᶠ y in atTop, q < cdf μ y := (tendsto_cdf_atTop μ).eventually (lt_mem_nhds hq1)
    obtain ⟨y, hy1, hy2⟩ := (h1.and (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨y, hy2, by rw [hcdf]; exact hy1.le⟩
  have hAbdd : BddBelow A := ⟨0, fun y hy => hy.1⟩
  have hz0 : 0 ≤ sInf A := le_csInf hAne (fun y hy => hy.1)
  refine ⟨by rw [hz]; exact hz0, ?_, ?_⟩
  · rw [hz, ← cdf_eq_real]
    have hcont : ContinuousWithinAt (cdf μ) (Set.Ioi (sInf A)) (sInf A) :=
      ((cdf μ).right_continuous (sInf A)).mono Set.Ioi_subset_Ici_self
    refine ge_of_tendsto hcont.tendsto (eventually_nhdsWithin_of_forall fun y hy => ?_)
    obtain ⟨a, haA, hay⟩ := exists_lt_of_csInf_lt hAne (show sInf A < y from hy)
    have h1 : q ≤ cdf μ a := by rw [← hcdf]; exact haA.2
    exact h1.trans ((cdf μ).mono hay.le)
  · rw [hz]
    set z := sInf A
    have hle : ∀ y < z, μ (Set.Iic y) ≤ ENNReal.ofReal q := by
      intro y hy
      by_cases hy0 : y < 0
      · calc μ (Set.Iic y) ≤ μ (Set.Iio 0) := measure_mono (fun x hx => lt_of_le_of_lt hx hy0)
          _ = 0 := hμ
          _ ≤ ENNReal.ofReal q := zero_le
      · push_neg at hy0
        have hnot : y ∉ A := fun hyA => absurd (csInf_le hAbdd hyA) (not_le.2 hy)
        have hlt : (μ (Set.Iic y)).toReal < q := by
          by_contra hc
          exact hnot ⟨hy0, not_lt.1 hc⟩
        exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq0.le).2 hlt.le
    have hU : Set.Iio z = ⋃ n : ℕ, Set.Iic (z - 1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hmono : Monotone (fun n : ℕ => Set.Iic (z - 1 / ((n : ℝ) + 1))) := by
      intro n k hnk
      have hnk' : (n : ℝ) ≤ k := by exact_mod_cast hnk
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact Set.Iic_subset_Iic.2 (by linarith)
    have hbound : μ (Set.Iio z) ≤ ENNReal.ofReal q := by
      rw [hU, hmono.measure_iUnion]
      refine iSup_le fun n => hle _ ?_
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hq0.le hbound

lemma nvCost_le_mismatch (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) (a : ℝ) :
    nvCost μ h p ≤ mismatch μ h p a := by
  obtain ⟨_, hR, hL⟩ := nvTarget_spec μ hμ hh hp
  set z := nvTarget μ h p
  have hph : 0 < p + h := by linarith
  show mismatch μ h p z ≤ mismatch μ h p a
  rcases le_total z a with hza | haz
  · have h1 := mismatch_sub_ge μ hint hh.le hp.le a z (Set.Iic z) measurableSet_Iic
      (sub_ge_Iic hh.le hp.le a z)
    have h2 : 0 ≤ (h + p) * μ.real (Set.Iic z) - p := by
      have := (div_le_iff₀ hph).1 hR
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hza) h2]
  · have h1 := mismatch_sub_ge μ hint hh.le hp.le a z (Set.Iio z) measurableSet_Iio
      (sub_ge_Iio hh.le hp.le a z)
    have h2 : (h + p) * μ.real (Set.Iio z) - p ≤ 0 := by
      have := (le_div_iff₀ hph).1 hL
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 haz) (neg_nonneg.2 h2)]

lemma nvCost_nonneg (μ : Measure ℝ) {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) : 0 ≤ nvCost μ h p := by
  unfold nvCost mismatch
  exact integral_nonneg fun x => lossAt_nonneg hh hp _ x

lemma mismatch_lintegral (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (y : ℝ) :
    ∫⁻ x, ENNReal.ofReal (lossAt h p y x) ∂μ = ENNReal.ofReal (mismatch μ h p y) :=
  (ofReal_integral_eq_lintegral_ofReal (loss_integrable μ hint hh hp y)
    (ae_of_all _ fun x => lossAt_nonneg hh hp y x)).symm

lemma lintegral_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y X : Ω → ℝ} (hY : Measurable Y) (hX : Measurable X) (hind : IndepFun Y X P)
    (G : ℝ × ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ω, G (Y ω, X ω) ∂P = ∫⁻ ω, (∫⁻ x, G (Y ω, x) ∂(P.map X)) ∂P := by
  have hlaw : P.map (fun ω => (Y ω, X ω)) = (P.map Y).prod (P.map X) :=
    hind.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable
  rw [← lintegral_map hG (hY.prodMk hX), hlaw, lintegral_prod _ hG.aemeasurable,
    lintegral_map (Measurable.lintegral_prod_right' (ν := P.map X) hG) hY]

lemma sum_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : ℕ → Ω → ℝ≥0∞)
    (s : Finset ℕ) :
    ∑ t ∈ s, ∫⁻ ω, f t ω ∂P ≤ ∫⁻ ω, ∑ t ∈ s, f t ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc ∫⁻ ω, f a ω ∂P + ∑ t ∈ s, ∫⁻ ω, f t ω ∂P
        ≤ ∫⁻ ω, f a ω ∂P + ∫⁻ ω, ∑ t ∈ s, f t ω ∂P := by gcongr
      _ ≤ ∫⁻ ω, (f a ω + ∑ t ∈ s, f t ω) ∂P := le_lintegral_add _ _
      _ = ∫⁻ ω, ∑ t ∈ insert a s, f t ω ∂P := by simp [Finset.sum_insert ha]

/-! ### Covering an arbitrary policy -/

noncomputable def kap (μ : Measure ℝ) (m L : ℕ) (s : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∫⁻ c, ENNReal.ofReal (gain m L c s j) ∂(Measure.infinitePi fun _ : ℕ => μ)

noncomputable def tailP {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (m : ℕ) (s : ℝ)
    (t : ℕ) : ℝ≥0∞ :=
  S.P {ω | s ≤ stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t}

noncomputable def blockTerm {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (m L : ℕ) (s : ℝ)
    (r k j : ℕ) (ω : S.Ω) : ℝ :=
  ind s (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + (k * L + r))) *
    gain m L (fun i => S.D (i + (k * L + r)) ω) s j


lemma demand_integrable {μ : Measure ℝ} (hint : Integrable id μ) (S : DemandEnv μ) (k : ℕ) :
    Integrable (S.D k) S.P := by
  have h1 : Integrable id (S.P.map (S.D k)) := by rw [S.law k]; exact hint
  exact h1.comp_measurable (demand_meas S k)

/-- The units on hand after ordering in period t that do not sell during their lifetime window
expire inside it, for any policy started from an empty store. -/
lemma window_env (m : ℕ) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (t : ℕ) :
    stockAfterOrder m d y t - ∑ j ∈ Finset.range m, d (t + j) ≤
      ∑ j ∈ Finset.range m, expiry m d y (t + j) := by
  have h := window_core m (fun i => preInv m d y (t + i)) (fun i => y (t + i))
    (fun i => d (t + i)) (fun i k => preInv_nonneg m d y _ k) (fun i => hd _) (fun i => rfl)
  simp only [add_zero] at h
  exact h

lemma block_cover (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ) (L b : ℕ) :
    ∑ j ∈ Finset.range L, ind s (stockAfterOrder m d y (j + b)) *
        gain m L (fun k => d (k + b)) s j ≤
      ∑ j ∈ Finset.range L, expiry m d y (j + b) := by
  have h := greedy m L hm (fun k => d (k + b)) s (fun j => stockAfterOrder m d y (j + b))
    (fun j => expiry m d y (j + b)) (fun j => expiry_nonneg m d y _) (fun j _ => by
      have h1 := window_env m d y hd (j + b)
      have e1 : ∑ i ∈ Finset.range m, d (j + b + i) = ∑ i ∈ Finset.range m, d (j + i + b) :=
        Finset.sum_congr rfl fun i _ => by rw [show j + b + i = j + i + b by omega]
      have e2 : ∑ i ∈ Finset.range m, expiry m d y (j + b + i) =
          ∑ i ∈ Finset.range m, expiry m d y (j + i + b) :=
        Finset.sum_congr rfl fun i _ => by rw [show j + b + i = j + i + b by omega]
      rw [e1, e2] at h1
      exact h1) 0
  rw [← Finset.range_eq_Ico] at h
  exact h

lemma sum_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (L : ℕ) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range L, f (k * L + j) =
      ∑ t ∈ Finset.range (K * L), f t := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, add_mul, one_mul, Finset.sum_range_add]

lemma grid_cover (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ)
    (L K r n : ℕ) (hK : K = 0 ∨ K * L + r ≤ n) :
    ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range L,
        ind s (stockAfterOrder m d y (j + (k * L + r))) *
          gain m L (fun i => d (i + (k * L + r))) s j ≤
      ∑ t ∈ Finset.range n, expiry m d y t := by
  calc ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range L,
        ind s (stockAfterOrder m d y (j + (k * L + r))) *
          gain m L (fun i => d (i + (k * L + r))) s j
      ≤ ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range L, expiry m d y (j + (k * L + r)) :=
        Finset.sum_le_sum fun k _ => block_cover m hm d y hd s L (k * L + r)
    _ = ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range L,
          (fun t => expiry m d y (t + r)) (k * L + j) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        show expiry m d y (j + (k * L + r)) = expiry m d y (k * L + j + r)
        congr 1
        ring
    _ = ∑ t ∈ Finset.range (K * L), expiry m d y (t + r) :=
        sum_blocks (fun t => expiry m d y (t + r)) L K
    _ = ∑ t ∈ Finset.Ico r (r + K * L), expiry m d y t := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        exact Finset.sum_congr rfl fun t _ => by rw [add_comm]
    _ ≤ ∑ t ∈ Finset.range n, expiry m d y t := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => expiry_nonneg m d y t
        intro t ht
        rw [Finset.mem_Ico] at ht
        rw [Finset.mem_range]
        rcases hK with hK | hK
        · subst hK
          omega
        · omega

lemma gain_meas (m L : ℕ) (hm : 1 ≤ m) (s : ℝ) (j : ℕ) :
    Measurable (fun c : ℕ → ℝ => gain m L c s j) :=
  (pack_meas hm (fun k (c : ℕ → ℝ) => c (L - 1 - k)) (fun k => measurable_pi_apply _) s
    (L - j)).sub
    (pack_meas hm (fun k (c : ℕ → ℝ) => c (L - 1 - k)) (fun k => measurable_pi_apply _) s
      (L - (j + 1)))

/-- A function of a variable known at period i is independent of anything determined by the
demands of periods i, i + 1, …. -/
lemma indep_future_env {μ : Measure ℝ} (S : DemandEnv μ) (i : ℕ) (Y : S.Ω → ℝ)
    (hY : Measurable[S.𝓕 i] Y) {β : Type*} [MeasurableSpace β] {f : ℝ → β}
    (hf : Measurable f) {γ : Type*} [MeasurableSpace γ] {G : S.Ω → γ}
    (hG : ∀ M : MeasurableSpace S.Ω, (∀ j : ℕ, Measurable[M] (S.D (i + j))) → Measurable[M] G) :
    IndepFun (fun ω => f (Y ω)) G S.P := by
  have hAm : ∀ k, Measurable (augSeq S i Y k) := by
    intro k
    cases k with
    | zero => exact hY.mono (S.𝓕.le _) le_rfl
    | succ l => exact demand_meas S _
  have hind := indep_iSup_of_disjoint (fun k => (hAm k).comap_le) (augSeq_iIndep S i Y hY).iIndep
    (S := ({0} : Set ℕ)) (T := {k : ℕ | 1 ≤ k}) (Set.disjoint_left.2 fun a ha hb => by
      rw [Set.mem_singleton_iff] at ha
      rw [Set.mem_setOf_eq] at hb
      omega)
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hind ?_) ?_
  · have hle : MeasurableSpace.comap (augSeq S i Y 0) inferInstance ≤
        ⨆ k ∈ ({0} : Set ℕ), MeasurableSpace.comap (augSeq S i Y k) inferInstance :=
      le_iSup₂ (f := fun k (_ : k ∈ ({0} : Set ℕ)) =>
        MeasurableSpace.comap (augSeq S i Y k) inferInstance) 0 rfl
    refine le_trans ?_ hle
    exact (hf.comp (comap_measurable (augSeq S i Y 0))).comap_le
  · apply Measurable.comap_le
    apply hG
    intro j
    have hle : MeasurableSpace.comap (augSeq S i Y (j + 1)) inferInstance ≤
        ⨆ k ∈ {k : ℕ | 1 ≤ k}, MeasurableSpace.comap (augSeq S i Y k) inferInstance :=
      le_iSup₂ (f := fun k (_ : k ∈ {k : ℕ | 1 ≤ k}) =>
        MeasurableSpace.comap (augSeq S i Y k) inferInstance) (j + 1) (by simp)
    exact (comap_measurable (augSeq S i Y (j + 1))).mono hle le_rfl

/-- The expected gain-weighted indicator of one block position. -/
lemma block_term {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (π : Policy S)
    (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (L b j : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (ind s (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + b)) *
        gain m L (fun i => S.D (i + b) ω) s j) ∂S.P =
      tailP S π m s (j + b) * kap μ m L s j := by
  unfold tailP kap
  have hYF : Measurable[S.𝓕 (j + b)]
      (fun ω => stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + b)) :=
    meas_stock S π m (j + b)
  have hY : Measurable
      (fun ω => stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + b)) :=
    hYF.mono (S.𝓕.le _) le_rfl
  have hfE : Measurable (fun y : ℝ => if s ≤ y then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hGc : Measurable (fun c : ℕ → ℝ => ENNReal.ofReal (gain m L c s j)) :=
    (gain_meas m L hm s j).ennreal_ofReal
  have hshift : Measurable (fun ω (k : ℕ) => S.D (k + b) ω) :=
    measurable_pi_lambda _ fun k => demand_meas S (k + b)
  have hG : Measurable (fun ω => ENNReal.ofReal (gain m L (fun i => S.D (i + b) ω) s j)) :=
    hGc.comp hshift
  have hind : IndepFun
      (fun ω => (fun y : ℝ => if s ≤ y then (1 : ℝ≥0∞) else 0)
        (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + b)))
      (fun ω => ENNReal.ofReal (gain m L (fun i => S.D (i + b) ω) s j)) S.P := by
    refine indep_future_env S (j + b) _ hYF hfE ?_
    intro M hM
    have e : (fun ω => ENNReal.ofReal (gain m L (fun i => S.D (i + b) ω) s j)) = fun ω =>
        ENNReal.ofReal
          (packing m (L - j) (fun k => S.D (j + (L - 1 - j - k) + b) ω) (fun _ => s) -
            packing m (L - (j + 1)) (fun k => S.D (j + (L - 1 - j - k) + b) ω) (fun _ => s)) := by
      funext ω
      rw [gain_future m L _ s j]
    have hM' : ∀ k, Measurable[M] (fun ω => S.D (j + (L - 1 - j - k) + b) ω) := by
      intro k
      have h1 := hM (L - 1 - j - k)
      rw [show j + (L - 1 - j - k) + b = j + b + (L - 1 - j - k) by omega]
      exact h1
    rw [e]
    exact ((pack_meas hm (fun k ω => S.D (j + (L - 1 - j - k) + b) ω) hM' s (L - j)).sub
      (pack_meas hm (fun k ω => S.D (j + (L - 1 - j - k) + b) ω) hM' s
        (L - (j + 1)))).ennreal_ofReal
  have e1 : (fun ω => ENNReal.ofReal
      (ind s (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + b)) *
        gain m L (fun i => S.D (i + b) ω) s j)) =
      (fun ω => (fun y : ℝ => if s ≤ y then (1 : ℝ≥0∞) else 0)
        (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + b))) *
      (fun ω => ENNReal.ofReal (gain m L (fun i => S.D (i + b) ω) s j)) := by
    funext ω
    simp only [Pi.mul_apply, ind]
    split_ifs <;> simp
  have hfY : Measurable (fun ω => (fun y : ℝ => if s ≤ y then (1 : ℝ≥0∞) else 0)
      (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + b))) := hfE.comp hY
  rw [e1, lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hfY hG hind]
  congr 1
  · have hset : MeasurableSet
        {ω | s ≤ stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + b)} :=
      measurableSet_le measurable_const hY
    rw [← lintegral_indicator_one hset]
    congr 1
  · have h2 := lintegral_map hGc hshift (μ := S.P)
    rw [demand_law_shift S b] at h2
    exact h2.symm

lemma gain_lintegral_sum {μ : Measure ℝ} [IsProbabilityMeasure μ] (m : ℕ) (hm : 1 ≤ m)
    (s : ℝ) (L : ℕ) :
    ∑ j ∈ Finset.range L,
        ∫⁻ c, ENNReal.ofReal (gain m L c s j) ∂(Measure.infinitePi fun _ : ℕ => μ) =
      ∫⁻ c, ENNReal.ofReal (packing m L c (fun _ => s)) ∂(Measure.infinitePi fun _ : ℕ => μ) := by
  rw [← lintegral_finsetSum _ fun j _ => (gain_meas m L hm s j).ennreal_ofReal]
  congr 1
  funext c
  rw [← gain_sum m L hm c s, ENNReal.ofReal_sum_of_nonneg fun j _ => gain_nonneg m L hm c s j]

/-- The covering inequality for an arbitrary policy, averaged over block offsets. -/
lemma nonstat_cover {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (π : Policy S) (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (L n : ℕ) (hL : 1 ≤ L) :
    (∫⁻ c, ENNReal.ofReal (packing m L c (fun _ => s)) ∂(Measure.infinitePi fun _ : ℕ => μ)) *
        ∑ t ∈ Finset.Ico L ((n / L - 1) * L), tailP S π m s t ≤
      (L : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal (∑ t ∈ Finset.range n,
        expiry m (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P := by
  obtain ⟨K, hKdef⟩ : ∃ K, K = n / L - 1 := ⟨_, rfl⟩
  rw [← hKdef]
  have hKr : ∀ r < L, K = 0 ∨ K * L + r ≤ n := by
    intro r hr
    rcases Nat.lt_or_ge (n / L) 2 with h | h
    · left
      omega
    · right
      have h2 := Nat.div_mul_le_self n L
      have h3 : 2 * L ≤ n / L * L := Nat.mul_le_mul_right L h
      rw [hKdef, Nat.sub_one_mul]
      omega
  have hTnn : ∀ r k j ω, 0 ≤ blockTerm S π m L s r k j ω := by
    intro r k j ω
    simp only [blockTerm, ind]
    split_ifs
    · rw [one_mul]; exact gain_nonneg m L hm _ s j
    · rw [zero_mul]
  -- pathwise bound
  have hpath : ∀ᵐ ω ∂S.P, ∑ r ∈ Finset.range L, ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range L,
      blockTerm S π m L s r k j ω ≤ (L : ℝ) * ∑ t ∈ Finset.range n,
        expiry m (fun k => S.D k ω) (fun k => π.y k ω) t := by
    filter_upwards [demand_ae_nonneg hμ S] with ω hω
    calc ∑ r ∈ Finset.range L, ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range L,
          blockTerm S π m L s r k j ω
        ≤ ∑ r ∈ Finset.range L, ∑ t ∈ Finset.range n,
            expiry m (fun k => S.D k ω) (fun k => π.y k ω) t :=
          Finset.sum_le_sum fun r hr => grid_cover m hm _ _ hω s L K r n
            (hKr r (Finset.mem_range.1 hr))
      _ = (L : ℝ) * ∑ t ∈ Finset.range n, expiry m (fun k => S.D k ω) (fun k => π.y k ω) t := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- expectation of the left side
  have hterm : ∀ r k j, ∫⁻ ω, ENNReal.ofReal (blockTerm S π m L s r k j ω) ∂S.P =
      tailP S π m s (j + (k * L + r)) * kap μ m L s j :=
    fun r k j => block_term S π m hm s L (k * L + r) j
  have hlhs : ∑ r ∈ Finset.range L, ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range L,
      tailP S π m s (j + (k * L + r)) * kap μ m L s j ≤
      (L : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal (∑ t ∈ Finset.range n,
        expiry m (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P := by
    calc ∑ r ∈ Finset.range L, ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range L,
          tailP S π m s (j + (k * L + r)) * kap μ m L s j
        = ∑ r ∈ Finset.range L, ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range L,
            ∫⁻ ω, ENNReal.ofReal (blockTerm S π m L s r k j ω) ∂S.P := by simp only [hterm]
      _ ≤ ∑ r ∈ Finset.range L, ∑ k ∈ Finset.range K,
            ∫⁻ ω, ∑ j ∈ Finset.range L, ENNReal.ofReal (blockTerm S π m L s r k j ω) ∂S.P :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun k _ => sum_lintegral_le S.P _ _
      _ ≤ ∑ r ∈ Finset.range L,
            ∫⁻ ω, ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range L,
              ENNReal.ofReal (blockTerm S π m L s r k j ω) ∂S.P :=
          Finset.sum_le_sum fun r _ => sum_lintegral_le S.P _ _
      _ ≤ ∫⁻ ω, ∑ r ∈ Finset.range L, ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range L,
            ENNReal.ofReal (blockTerm S π m L s r k j ω) ∂S.P := sum_lintegral_le S.P _ _
      _ = ∫⁻ ω, ENNReal.ofReal (∑ r ∈ Finset.range L, ∑ k ∈ Finset.range K,
            ∑ j ∈ Finset.range L, blockTerm S π m L s r k j ω) ∂S.P := by
          congr 1
          funext ω
          rw [ENNReal.ofReal_sum_of_nonneg fun r _ => Finset.sum_nonneg fun k _ =>
            Finset.sum_nonneg fun j _ => hTnn r k j ω]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun j _ => hTnn r k j ω]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hTnn r k j ω]
      _ ≤ ∫⁻ ω, ENNReal.ofReal ((L : ℝ) * ∑ t ∈ Finset.range n,
            expiry m (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P :=
          lintegral_mono_ae (hpath.mono fun ω hω => ENNReal.ofReal_le_ofReal hω)
      _ = (L : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal (∑ t ∈ Finset.range n,
            expiry m (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P := by
          rw [← lintegral_const_mul' (L : ℝ≥0∞) _ (ENNReal.natCast_ne_top L)]
          congr 1
          funext ω
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg L), ENNReal.ofReal_natCast]
  -- rearrange the left side
  have hre : ∑ r ∈ Finset.range L, ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range L,
      tailP S π m s (j + (k * L + r)) * kap μ m L s j =
      ∑ j ∈ Finset.range L, kap μ m L s j *
        ∑ t ∈ Finset.range (K * L), tailP S π m s (t + j) := by
    calc ∑ r ∈ Finset.range L, ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range L,
          tailP S π m s (j + (k * L + r)) * kap μ m L s j
        = ∑ r ∈ Finset.range L, ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range K,
            tailP S π m s (j + (k * L + r)) * kap μ m L s j :=
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.range L, ∑ r ∈ Finset.range L, ∑ k ∈ Finset.range K,
            tailP S π m s (j + (k * L + r)) * kap μ m L s j := Finset.sum_comm
      _ = ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range L,
            tailP S π m s (j + (k * L + r)) * kap μ m L s j :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range L,
            (fun u => tailP S π m s (u + j) * kap μ m L s j) (k * L + r) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun r _ => ?_
          show tailP S π m s (j + (k * L + r)) * kap μ m L s j =
            tailP S π m s (k * L + r + j) * kap μ m L s j
          rw [show j + (k * L + r) = k * L + r + j by ring]
      _ = ∑ j ∈ Finset.range L, ∑ t ∈ Finset.range (K * L),
            tailP S π m s (t + j) * kap μ m L s j :=
          Finset.sum_congr rfl fun j _ =>
            sum_blocks (fun u => tailP S π m s (u + j) * kap μ m L s j) L K
      _ = ∑ j ∈ Finset.range L, kap μ m L s j *
            ∑ t ∈ Finset.range (K * L), tailP S π m s (t + j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hsub : ∀ j ∈ Finset.range L,
      ∑ t ∈ Finset.Ico L (K * L), tailP S π m s t ≤
        ∑ t ∈ Finset.range (K * L), tailP S π m s (t + j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e : ∑ t ∈ Finset.range (K * L), tailP S π m s (t + j) =
        ∑ t ∈ Finset.Ico j (j + K * L), tailP S π m s t := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact Finset.sum_congr rfl fun t _ => by rw [add_comm]
    rw [e]
    refine Finset.sum_le_sum_of_subset fun t ht => ?_
    rw [Finset.mem_Ico] at ht ⊢
    omega
  calc (∫⁻ c, ENNReal.ofReal (packing m L c (fun _ => s)) ∂(Measure.infinitePi fun _ : ℕ => μ)) *
        ∑ t ∈ Finset.Ico L (K * L), tailP S π m s t
      = ∑ j ∈ Finset.range L, kap μ m L s j * ∑ t ∈ Finset.Ico L (K * L), tailP S π m s t := by
        rw [← gain_lintegral_sum m hm s L, Finset.sum_mul]
        rfl
    _ ≤ ∑ j ∈ Finset.range L, kap μ m L s j *
          ∑ t ∈ Finset.range (K * L), tailP S π m s (t + j) :=
        Finset.sum_le_sum fun j hj => mul_le_mul_right (hsub j hj) _
    _ = _ := hre.symm
    _ ≤ _ := hlhs

/-! ### Splitting a block -/

/-- Cutting a block in two loses at most one window, whose surplus is at most s. -/
lemma pack_split (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ) (hs : 0 ≤ s)
    (n L : ℕ) :
    packing m (n + L) d (fun _ => s) ≤
      packing m n d (fun _ => s) + packing m L (fun k => d (k + n)) (fun _ => s) + s := by
  obtain ⟨J, hJ, e⟩ := packing_attained m (n + L) hm d (fun _ => s)
  have hJ' : (∀ i ∈ J, i + m ≤ n + L) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  rw [e, ← Finset.sum_filter_add_sum_filter_not J (fun i => i + m ≤ n),
    ← Finset.sum_filter_add_sum_filter_not (J.filter fun i => ¬ (i + m ≤ n)) (fun i => n ≤ i)]
  have h1 : ∑ i ∈ J.filter (fun i => i + m ≤ n), windowSurplus m d (fun _ => s) i ≤
      packing m n d (fun _ => s) := by
    refine le_packing hm d _ ?_
    show (∀ i ∈ J.filter (fun i => i + m ≤ n), i + m ≤ n) ∧
      ∀ i ∈ J.filter (fun i => i + m ≤ n), ∀ j ∈ J.filter (fun i => i + m ≤ n),
        i < j → i + m ≤ j
    exact ⟨fun i hi => (Finset.mem_filter.1 hi).2, fun i hi j hj hij =>
      hJ'.2 i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 hij⟩
  have hJ2mem : ∀ i ∈ (J.filter fun i => ¬ (i + m ≤ n)).filter (fun i => n ≤ i),
      i ∈ J ∧ n ≤ i := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_filter] at hi
    exact ⟨hi.1.1, hi.2⟩
  have h2 : ∑ i ∈ (J.filter fun i => ¬ (i + m ≤ n)).filter (fun i => n ≤ i),
      windowSurplus m d (fun _ => s) i ≤ packing m L (fun k => d (k + n)) (fun _ => s) := by
    have hinj : Set.InjOn (fun i => i - n)
        ((J.filter fun i => ¬ (i + m ≤ n)).filter (fun i => n ≤ i) : Set ℕ) := by
      intro a ha b hb hab
      have ha2 := (hJ2mem a ha).2
      have hb2 := (hJ2mem b hb).2
      simp only at hab
      omega
    have hmem : ((J.filter fun i => ¬ (i + m ≤ n)).filter (fun i => n ≤ i)).image
        (fun i => i - n) ∈ windowCollections m L := by
      show (∀ i ∈ ((J.filter fun i => ¬ (i + m ≤ n)).filter (fun i => n ≤ i)).image
          (fun i => i - n), i + m ≤ L) ∧
        ∀ i ∈ ((J.filter fun i => ¬ (i + m ≤ n)).filter (fun i => n ≤ i)).image (fun i => i - n),
        ∀ j ∈ ((J.filter fun i => ¬ (i + m ≤ n)).filter (fun i => n ≤ i)).image (fun i => i - n),
          i < j → i + m ≤ j
      constructor
      · intro i hi
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
        have ha1 := hJ'.1 a (hJ2mem a ha).1
        have ha2 := (hJ2mem a ha).2
        omega
      · intro i hi j hj hij
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
        have ha2 := (hJ2mem a ha).2
        have hb2 := (hJ2mem b hb).2
        have hab : a < b := by omega
        have := hJ'.2 a (hJ2mem a ha).1 b (hJ2mem b hb).1 hab
        omega
    have e2 : ∑ i ∈ (J.filter fun i => ¬ (i + m ≤ n)).filter (fun i => n ≤ i),
        windowSurplus m d (fun _ => s) i =
        ∑ i ∈ ((J.filter fun i => ¬ (i + m ≤ n)).filter (fun i => n ≤ i)).image (fun i => i - n),
          windowSurplus m (fun k => d (k + n)) (fun _ => s) i := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi2 := (hJ2mem i hi).2
      simp only [windowSurplus]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      omega
    rw [e2]
    exact le_packing hm _ _ hmem
  have hJ3mem : ∀ i ∈ (J.filter fun i => ¬ (i + m ≤ n)).filter (fun i => ¬ (n ≤ i)),
      i ∈ J ∧ n < i + m ∧ i < n := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_filter] at hi
    exact ⟨hi.1.1, by omega, by omega⟩
  have hcard : ((J.filter fun i => ¬ (i + m ≤ n)).filter (fun i => ¬ (n ≤ i))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨haJ, ha1, ha2⟩ := hJ3mem a ha
    obtain ⟨hbJ, hb1, hb2⟩ := hJ3mem b hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hab | hab
    · have := hJ'.2 a haJ b hbJ hab
      omega
    · have := hJ'.2 b hbJ a haJ hab
      omega
  have h3 : ∑ i ∈ (J.filter fun i => ¬ (i + m ≤ n)).filter (fun i => ¬ (n ≤ i)),
      windowSurplus m d (fun _ => s) i ≤ s := by
    calc ∑ i ∈ (J.filter fun i => ¬ (i + m ≤ n)).filter (fun i => ¬ (n ≤ i)),
          windowSurplus m d (fun _ => s) i
        ≤ ∑ i ∈ (J.filter fun i => ¬ (i + m ≤ n)).filter (fun i => ¬ (n ≤ i)), s :=
          Finset.sum_le_sum fun i _ => by
            simp only [windowSurplus]
            have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.range m) => hd (i + j))
            linarith
      _ = ((J.filter fun i => ¬ (i + m ≤ n)).filter (fun i => ¬ (n ≤ i))).card * s := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * s := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hs
      _ = s := one_mul s
  linarith

noncomputable def meanPack {μ : Measure ℝ} (S : DemandEnv μ) (m n : ℕ) (s : ℝ) : ℝ :=
  ∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P

lemma pack_shift_mean {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m)
    (S : DemandEnv μ) (s : ℝ) (L b : ℕ) :
    ∫ ω, packing m L (fun k => S.D (k + b) ω) (fun _ => s) ∂S.P =
      ∫ c, packing m L c (fun _ => s) ∂(Measure.infinitePi fun _ : ℕ => μ) := by
  have hX : Measurable (fun ω (t : ℕ) => S.D (t + b) ω) :=
    measurable_pi_lambda _ fun t => demand_meas S (t + b)
  have hF : Measurable (fun c : ℕ → ℝ => packing m L c (fun _ => s)) :=
    pack_meas hm (fun j (c : ℕ → ℝ) => c j) (fun j => measurable_pi_apply j) s L
  rw [← demand_law_shift S b, integral_map hX.aemeasurable hF.aestronglyMeasurable]

lemma mean_split {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) {m : ℕ} (hm : 1 ≤ m) (S : DemandEnv μ) (s : ℝ) (hs : 0 ≤ s)
    (n L : ℕ) :
    meanPack S m (n + L) s ≤ meanPack S m n s + meanPack S m L s + s := by
  have hDm := demand_meas S
  have hDi := demand_integrable hint S
  have hI1 := pack_integrable hm S.D hDm hDi s (n + L)
  have hI2 := pack_integrable hm S.D hDm hDi s n
  have hI3 := pack_integrable hm (fun k ω => S.D (k + n) ω) (fun k => hDm _) (fun k => hDi _) s L
  have hshift : ∫ ω, packing m L (fun k => S.D (k + n) ω) (fun _ => s) ∂S.P =
      meanPack S m L s := by
    rw [pack_shift_mean hm S s L n]
    have := pack_shift_mean hm S s L 0
    simp only [add_zero] at this
    exact this.symm
  have hI4 : Integrable (fun ω => packing m n (fun k => S.D k ω) (fun _ => s) +
      packing m L (fun k => S.D (k + n) ω) (fun _ => s)) S.P := hI2.add hI3
  have hmono : ∫ ω, packing m (n + L) (fun k => S.D k ω) (fun _ => s) ∂S.P ≤
      ∫ ω, (packing m n (fun k => S.D k ω) (fun _ => s) +
        packing m L (fun k => S.D (k + n) ω) (fun _ => s) + s) ∂S.P :=
    integral_mono_ae hI1 (hI4.add (integrable_const s))
      (by
        filter_upwards [demand_ae_nonneg hμ S] with ω hω
        exact pack_split m hm (fun k => S.D k ω) hω s hs n L)
  rw [integral_add hI4 (integrable_const s), integral_add hI2 hI3, integral_const,
    hshift] at hmono
  have e1 : ∫ ω, packing m (n + L) (fun k => S.D k ω) (fun _ => s) ∂S.P =
      meanPack S m (n + L) s := rfl
  have e2 : ∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P = meanPack S m n s := rfl
  rw [e1, e2] at hmono
  simpa using hmono

lemma meanPack_nonneg {μ : Measure ℝ} {m : ℕ} (hm : 1 ≤ m) (S : DemandEnv μ) (n : ℕ) (s : ℝ) :
    0 ≤ meanPack S m n s :=
  integral_nonneg fun ω => pack_nonneg hm _ s n

lemma meanPack_zero {μ : Measure ℝ} {m : ℕ} (hm : 1 ≤ m) (S : DemandEnv μ) (s : ℝ) :
    meanPack S m 0 s = 0 := by
  unfold meanPack
  have e : (fun ω => packing m 0 (fun k => S.D k ω) (fun _ => s)) = fun _ => 0 := by
    funext ω
    exact (packing_recursion m hm _).1 _ 0 (by omega)
  rw [e, integral_zero]

/-- The expiry rate is at most the block average plus s / L. -/
lemma W_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) {m : ℕ} (hm : 1 ≤ m) (S : DemandEnv μ) (s : ℝ) (hs : 0 ≤ s)
    (L : ℕ) (hL : 1 ≤ L) (W : ℝ)
    (hW : Tendsto (fun n : ℕ => (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) / n)
      atTop (nhds W)) :
    W ≤ (meanPack S m L s + s) / L := by
  have hW' : Tendsto (fun n : ℕ => meanPack S m n s / n) atTop (nhds W) := hW
  have hk : ∀ k : ℕ, meanPack S m (k * L) s ≤ k * (meanPack S m L s + s) := by
    intro k
    induction k with
    | zero => simp [meanPack_zero hm S s]
    | succ k ih =>
      have h1 := mean_split hμ hint hm S s hs (k * L) L
      rw [show (k + 1) * L = k * L + L by ring]
      push_cast
      linarith
  have hsub : Tendsto (fun k : ℕ => meanPack S m (k * L) s / ((k * L : ℕ) : ℝ)) atTop
      (nhds W) :=
    hW'.comp (tendsto_atTop_atTop.2 fun N => ⟨N, fun k hk => le_trans hk (by nlinarith)⟩)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have haL := meanPack_nonneg hm S L s
  refine le_of_tendsto' hsub fun k => ?_
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    simp only [zero_mul, Nat.cast_zero, div_zero]
    positivity
  · have hkL : (0 : ℝ) < ((k * L : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hpos hL
    rw [div_le_div_iff₀ hkL hLpos]
    have := hk k
    push_cast
    nlinarith

/-! ### The tail transform dominates the uniform law -/

lemma pit_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ) (hb : 0 ≤ b) :
    ν {y | (ν (Set.Ici y)).toReal ≤ b} ≤ ENNReal.ofReal b := by
  rcases le_or_gt 1 b with hb1 | hb1
  · calc ν {y | (ν (Set.Ici y)).toReal ≤ b} ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal b := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hb1
  rcases ({y | (ν (Set.Ici y)).toReal ≤ b} : Set ℝ).eq_empty_or_nonempty with hSe | hSne
  · rw [hSe, measure_empty]
    exact zero_le
  have hup : ∀ y ∈ {y | (ν (Set.Ici y)).toReal ≤ b}, ∀ y', y ≤ y' →
      y' ∈ {y | (ν (Set.Ici y)).toReal ≤ b} := by
    intro y hy y' hyy'
    show (ν (Set.Ici y')).toReal ≤ b
    exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.Ici_subset_Ici.2 hyy'))) hy
  have hbdd : BddBelow {y | (ν (Set.Ici y)).toReal ≤ b} := by
    have hmono : Monotone (fun k : ℕ => Set.Ici (-(k : ℝ))) := by
      intro a c hac
      have : (a : ℝ) ≤ c := by exact_mod_cast hac
      exact Set.Ici_subset_Ici.2 (by linarith)
    have ht := tendsto_measure_iUnion_atTop (μ := ν) hmono
    have hU : (⋃ k : ℕ, Set.Ici (-(k : ℝ))) = Set.univ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_Ici, Set.mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_ge (-y)
      exact ⟨k, by linarith⟩
    rw [hU, measure_univ] at ht
    have hlt : ENNReal.ofReal b < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hb1
    obtain ⟨k, hk⟩ := (ht.eventually (lt_mem_nhds hlt)).exists
    refine ⟨-(k : ℝ), fun y hy => ?_⟩
    by_contra hcon
    push_neg at hcon
    have h1 := hup y hy (-(k : ℝ)) hcon.le
    have h2 : ν (Set.Ici (-(k : ℝ))) ≤ ENNReal.ofReal b :=
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).2 h1
    exact absurd hk (not_lt.2 h2)
  have hIoi : Set.Ioi (sInf {y | (ν (Set.Ici y)).toReal ≤ b}) ⊆
      {y | (ν (Set.Ici y)).toReal ≤ b} := by
    intro y hy
    obtain ⟨y', hy'S, hy'⟩ := exists_lt_of_csInf_lt hSne hy
    exact hup y' hy'S y hy'.le
  have hSsub : {y | (ν (Set.Ici y)).toReal ≤ b} ⊆
      Set.Ici (sInf {y | (ν (Set.Ici y)).toReal ≤ b}) := fun y hy => csInf_le hbdd hy
  by_cases hy0 : sInf {y | (ν (Set.Ici y)).toReal ≤ b} ∈ {y | (ν (Set.Ici y)).toReal ≤ b}
  · calc ν {y | (ν (Set.Ici y)).toReal ≤ b}
        ≤ ν (Set.Ici (sInf {y | (ν (Set.Ici y)).toReal ≤ b})) := measure_mono hSsub
      _ ≤ ENNReal.ofReal b := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).2 hy0
  · have hSsub' : {y | (ν (Set.Ici y)).toReal ≤ b} ⊆
        Set.Ioi (sInf {y | (ν (Set.Ici y)).toReal ≤ b}) := by
      intro y hy
      have h1 : sInf {y | (ν (Set.Ici y)).toReal ≤ b} ≤ y := hSsub hy
      rcases h1.lt_or_eq with h2 | h2
      · exact h2
      · exfalso
        apply hy0
        rw [h2]
        exact hy
    have hU : Set.Ioi (sInf {y | (ν (Set.Ici y)).toReal ≤ b}) =
        ⋃ k : ℕ, Set.Ici (sInf {y | (ν (Set.Ici y)).toReal ≤ b} + 1 / ((k : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨k, by linarith⟩
      · rintro ⟨k, hk⟩
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    have hmono : Monotone (fun k : ℕ =>
        Set.Ici (sInf {y | (ν (Set.Ici y)).toReal ≤ b} + 1 / ((k : ℝ) + 1))) := by
      intro a c hac
      have hac' : (a : ℝ) ≤ c := by exact_mod_cast hac
      have h1 : 1 / ((c : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact Set.Ici_subset_Ici.2 (by linarith)
    calc ν {y | (ν (Set.Ici y)).toReal ≤ b}
        ≤ ν (Set.Ioi (sInf {y | (ν (Set.Ici y)).toReal ≤ b})) := measure_mono hSsub'
      _ = ⨆ k : ℕ, ν (Set.Ici (sInf {y | (ν (Set.Ici y)).toReal ≤ b} + 1 / ((k : ℝ) + 1))) := by
          rw [hU, hmono.measure_iUnion]
      _ ≤ ENNReal.ofReal b := iSup_le fun k => by
          have hk : sInf {y | (ν (Set.Ici y)).toReal ≤ b} + 1 / ((k : ℝ) + 1) ∈
              {y | (ν (Set.Ici y)).toReal ≤ b} := by
            apply hIoi
            show sInf {y | (ν (Set.Ici y)).toReal ≤ b} <
              sInf {y | (ν (Set.Ici y)).toReal ≤ b} + 1 / ((k : ℝ) + 1)
            have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
            linarith
          exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).2 hk

lemma dominance (ν : Measure ℝ) [IsProbabilityMeasure ν] (φ : ℝ → ℝ) (hφ : Monotone φ)
    (hφ0 : ∀ u, 0 ≤ φ u) :
    ∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (φ u) ≤
      ∫⁻ y, ENNReal.ofReal (φ (ν (Set.Ici y)).toReal) ∂ν := by
  have hF : Antitone (fun y : ℝ => (ν (Set.Ici y)).toReal) := fun a b hab =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ici_subset_Ici.2 hab))
  have hφm : Measurable φ := hφ.measurable
  have hFm : Measurable (fun y : ℝ => (ν (Set.Ici y)).toReal) := hF.measurable
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun u => hφ0 u) hφm.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun y => hφ0 _) (hφm.comp hFm).aemeasurable]
  refine lintegral_mono fun t => ?_
  rw [Measure.restrict_apply' measurableSet_Ioc]
  rcases ({u : ℝ | t < φ u} ∩ Set.Ioc (0 : ℝ) 1).eq_empty_or_nonempty with hUe | hUne
  · rw [hUe, measure_empty]
    exact zero_le
  have hbdd : BddBelow ({u : ℝ | t < φ u} ∩ Set.Ioc (0 : ℝ) 1) := ⟨0, fun u hu => hu.2.1.le⟩
  have hb0 : 0 ≤ sInf ({u : ℝ | t < φ u} ∩ Set.Ioc (0 : ℝ) 1) :=
    le_csInf hUne fun u hu => hu.2.1.le
  have h1 : volume ({u : ℝ | t < φ u} ∩ Set.Ioc (0 : ℝ) 1) ≤
      ENNReal.ofReal (1 - sInf ({u : ℝ | t < φ u} ∩ Set.Ioc (0 : ℝ) 1)) := by
    calc volume ({u : ℝ | t < φ u} ∩ Set.Ioc (0 : ℝ) 1)
        ≤ volume (Set.Icc (sInf ({u : ℝ | t < φ u} ∩ Set.Ioc (0 : ℝ) 1)) 1) :=
          measure_mono fun u hu => ⟨csInf_le hbdd hu, hu.2.2⟩
      _ = ENNReal.ofReal (1 - sInf ({u : ℝ | t < φ u} ∩ Set.Ioc (0 : ℝ) 1)) := Real.volume_Icc
  have h2 : {y : ℝ | sInf ({u : ℝ | t < φ u} ∩ Set.Ioc (0 : ℝ) 1) < (ν (Set.Ici y)).toReal} ⊆
      {y | t < φ (ν (Set.Ici y)).toReal} := by
    intro y hy
    obtain ⟨u, huU, hu⟩ := exists_lt_of_csInf_lt hUne hy
    exact lt_of_lt_of_le huU.1 (hφ hu.le)
  have h3 : ENNReal.ofReal (1 - sInf ({u : ℝ | t < φ u} ∩ Set.Ioc (0 : ℝ) 1)) ≤
      ν {y : ℝ | sInf ({u : ℝ | t < φ u} ∩ Set.Ioc (0 : ℝ) 1) < (ν (Set.Ici y)).toReal} := by
    have hc : {y : ℝ | sInf ({u : ℝ | t < φ u} ∩ Set.Ioc (0 : ℝ) 1) < (ν (Set.Ici y)).toReal} =
        {y | (ν (Set.Ici y)).toReal ≤ sInf ({u : ℝ | t < φ u} ∩ Set.Ioc (0 : ℝ) 1)}ᶜ := by
      ext y
      simp [not_le]
    have hmeas : MeasurableSet
        {y : ℝ | (ν (Set.Ici y)).toReal ≤ sInf ({u : ℝ | t < φ u} ∩ Set.Ioc (0 : ℝ) 1)} :=
      measurableSet_le hFm measurable_const
    rw [hc, measure_compl hmeas (measure_ne_top _ _), measure_univ]
    have := pit_le ν _ hb0
    calc ENNReal.ofReal (1 - sInf ({u : ℝ | t < φ u} ∩ Set.Ioc (0 : ℝ) 1))
        = 1 - ENNReal.ofReal (sInf ({u : ℝ | t < φ u} ∩ Set.Ioc (0 : ℝ) 1)) := by
          rw [ENNReal.ofReal_sub _ hb0, ENNReal.ofReal_one]
      _ ≤ 1 - ν {y | (ν (Set.Ici y)).toReal ≤ sInf ({u : ℝ | t < φ u} ∩ Set.Ioc (0 : ℝ) 1)} :=
          tsub_le_tsub_left this 1
  exact h1.trans (h3.trans (measure_mono h2))

/-- The integral that produces the factor 1 - 1/e. -/
lemma phi_integral (A c : ℝ) (hc : 0 ≤ c) :
    ENNReal.ofReal ((1 - Real.exp (-1)) * A - c) ≤
      ∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (if 0 < u then max 0 (A - c / u) else 0) := by
  have ha0 : 0 < Real.exp (-1) := Real.exp_pos _
  have ha1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hcont : ContinuousOn (fun u : ℝ => A - c / u) (Set.uIcc (Real.exp (-1)) 1) := by
    refine continuousOn_const.sub (continuousOn_const.div continuousOn_id fun x hx => ?_)
    rw [Set.uIcc_of_le ha1.le] at hx
    exact (lt_of_lt_of_le ha0 hx.1).ne'
  have hii : IntervalIntegrable (fun u : ℝ => A - c / u) volume (Real.exp (-1)) 1 :=
    hcont.intervalIntegrable
  have hinv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume (Real.exp (-1)) 1 := by
    refine (continuousOn_inv₀.mono fun x hx => ?_).intervalIntegrable
    rw [Set.uIcc_of_le ha1.le] at hx
    exact (lt_of_lt_of_le ha0 hx.1).ne'
  have hval : ∫ u in (Real.exp (-1))..1, (A - c / u) = (1 - Real.exp (-1)) * A - c := by
    have e1 : (fun u : ℝ => A - c / u) = fun u => A - c * u⁻¹ := by
      funext u
      rw [div_eq_mul_inv]
    rw [e1, intervalIntegral.integral_sub intervalIntegrable_const (hinv.const_mul c),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_inv_of_pos ha0 one_pos]
    have e2 : Real.log (1 / Real.exp (-1)) = 1 := by
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    rw [e2, smul_eq_mul]
    ring
  have hint : IntegrableOn (fun u : ℝ => A - c / u) (Set.Ioc (Real.exp (-1)) 1) := hii.1
  have hcont2 : ContinuousOn (fun u : ℝ => max 0 (A - c / u)) (Set.uIcc (Real.exp (-1)) 1) :=
    continuous_max.comp_continuousOn (continuousOn_const.prodMk hcont)
  have hint2 : IntegrableOn (fun u : ℝ => max 0 (A - c / u)) (Set.Ioc (Real.exp (-1)) 1) :=
    (hcont2.intervalIntegrable (μ := volume)).1
  calc ENNReal.ofReal ((1 - Real.exp (-1)) * A - c)
      = ENNReal.ofReal (∫ u in Set.Ioc (Real.exp (-1)) 1, (A - c / u)) := by
        rw [← intervalIntegral.integral_of_le ha1.le, hval]
    _ ≤ ENNReal.ofReal (∫ u in Set.Ioc (Real.exp (-1)) 1, max 0 (A - c / u)) :=
        ENNReal.ofReal_le_ofReal (setIntegral_mono hint hint2 fun u => le_max_right _ _)
    _ = ∫⁻ u in Set.Ioc (Real.exp (-1)) 1, ENNReal.ofReal (max 0 (A - c / u)) :=
        ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun u => le_max_left _ _)
    _ ≤ ∫⁻ u in Set.Ioc (Real.exp (-1)) 1,
          ENNReal.ofReal (if 0 < u then max 0 (A - c / u) else 0) := by
        refine setLIntegral_mono' measurableSet_Ioc fun u hu => le_of_eq ?_
        rw [if_pos (lt_trans ha0 hu.1)]
    _ ≤ ∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (if 0 < u then max 0 (A - c / u) else 0) :=
        lintegral_mono_set (Set.Ioc_subset_Ioc_left ha0.le)

/-! ### One horizon of an arbitrary policy -/

lemma tail_split {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (m : ℕ) (s : ℝ) (L n : ℕ)
    (hL : 1 ≤ L) :
    ∑ t ∈ Finset.range n, tailP S π m s t ≤
      ∑ t ∈ Finset.Ico L ((n / L - 1) * L), tailP S π m s t + 3 * L := by
  have h2 := Nat.div_add_mod n L
  have h3 := Nat.mod_lt n (show 0 < L by omega)
  have h4 : (n / L - 1) * L = n / L * L - L := Nat.sub_one_mul _ _
  have h5 : n / L * L = L * (n / L) := Nat.mul_comm _ _
  have hdisj : Disjoint (Finset.Ico L ((n / L - 1) * L))
      (Finset.range L ∪ Finset.Ico ((n / L - 1) * L) n) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_range] at ht ht'
    omega
  have hsub : Finset.range n ⊆ Finset.Ico L ((n / L - 1) * L) ∪
      (Finset.range L ∪ Finset.Ico ((n / L - 1) * L) n) := by
    intro t ht
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_range] at ht ⊢
    omega
  have hcard : (Finset.range L ∪ Finset.Ico ((n / L - 1) * L) n).card ≤ 3 * L := by
    calc (Finset.range L ∪ Finset.Ico ((n / L - 1) * L) n).card
        ≤ (Finset.range L).card + (Finset.Ico ((n / L - 1) * L) n).card :=
          Finset.card_union_le _ _
      _ = L + (n - (n / L - 1) * L) := by rw [Finset.card_range, Nat.card_Ico]
      _ ≤ 3 * L := by omega
  calc ∑ t ∈ Finset.range n, tailP S π m s t
      ≤ ∑ t ∈ Finset.Ico L ((n / L - 1) * L) ∪
          (Finset.range L ∪ Finset.Ico ((n / L - 1) * L) n), tailP S π m s t :=
        Finset.sum_le_sum_of_subset hsub
    _ = ∑ t ∈ Finset.Ico L ((n / L - 1) * L), tailP S π m s t +
          ∑ t ∈ Finset.range L ∪ Finset.Ico ((n / L - 1) * L) n, tailP S π m s t :=
        Finset.sum_union hdisj
    _ ≤ ∑ t ∈ Finset.Ico L ((n / L - 1) * L), tailP S π m s t + 3 * L := by
        gcongr
        calc ∑ t ∈ Finset.range L ∪ Finset.Ico ((n / L - 1) * L) n, tailP S π m s t
            ≤ ∑ t ∈ Finset.range L ∪ Finset.Ico ((n / L - 1) * L) n, (1 : ℝ≥0∞) :=
              Finset.sum_le_sum fun t _ => prob_le_one
          _ = ((Finset.range L ∪ Finset.Ico ((n / L - 1) * L) n).card : ℝ≥0∞) := by simp
          _ ≤ 3 * L := by exact_mod_cast hcard

lemma div_bound {a b c n L x : ℝ} (hn : 0 < n) (hL : 0 < L)
    (h : x * n * L ≤ a * L + b * L + c * n) : x ≤ a / n + b / n + c / L := by
  rw [← add_div, div_add_div _ _ hn.ne' hL.ne', le_div_iff₀ (mul_pos hn hL)]
  linarith


/-! ### Overlapping blocks -/

/-- Blocks of length L that overlap in m - 1 periods contain every lifetime window, so a cut
costs nothing. -/
lemma pack_overlap (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (n k : ℕ) (hn : m ≤ n + 1) :
    packing m (n + k) d (fun _ => s) ≤
      packing m n d (fun _ => s) +
        packing m (k + m - 1) (fun t => d (t + (n + 1 - m))) (fun _ => s) := by
  obtain ⟨J, hJ, e⟩ := packing_attained m (n + k) hm d (fun _ => s)
  have hJ' : (∀ i ∈ J, i + m ≤ n + k) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  rw [e, ← Finset.sum_filter_add_sum_filter_not J (fun i => i + m ≤ n)]
  have h1 : ∑ i ∈ J.filter (fun i => i + m ≤ n), windowSurplus m d (fun _ => s) i ≤
      packing m n d (fun _ => s) := by
    refine le_packing hm d _ ?_
    show (∀ i ∈ J.filter (fun i => i + m ≤ n), i + m ≤ n) ∧
      ∀ i ∈ J.filter (fun i => i + m ≤ n), ∀ j ∈ J.filter (fun i => i + m ≤ n),
        i < j → i + m ≤ j
    exact ⟨fun i hi => (Finset.mem_filter.1 hi).2, fun i hi j hj hij =>
      hJ'.2 i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 hij⟩
  have hJ2mem : ∀ i ∈ J.filter (fun i => ¬ (i + m ≤ n)), i ∈ J ∧ n + 1 - m ≤ i := by
    intro i hi
    rw [Finset.mem_filter] at hi
    exact ⟨hi.1, by omega⟩
  have hinj : Set.InjOn (fun i => i - (n + 1 - m))
      (J.filter (fun i => ¬ (i + m ≤ n)) : Set ℕ) := by
    intro a ha b hb hab
    have ha2 := (hJ2mem a ha).2
    have hb2 := (hJ2mem b hb).2
    simp only at hab
    omega
  have hmem : (J.filter (fun i => ¬ (i + m ≤ n))).image (fun i => i - (n + 1 - m)) ∈
      windowCollections m (k + m - 1) := by
    show (∀ i ∈ (J.filter (fun i => ¬ (i + m ≤ n))).image (fun i => i - (n + 1 - m)),
        i + m ≤ k + m - 1) ∧
      ∀ i ∈ (J.filter (fun i => ¬ (i + m ≤ n))).image (fun i => i - (n + 1 - m)),
      ∀ j ∈ (J.filter (fun i => ¬ (i + m ≤ n))).image (fun i => i - (n + 1 - m)),
        i < j → i + m ≤ j
    constructor
    · intro i hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
      have ha1 := hJ'.1 a (hJ2mem a ha).1
      have ha2 := (hJ2mem a ha).2
      omega
    · intro i hi j hj hij
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
      have ha2 := (hJ2mem a ha).2
      have hb2 := (hJ2mem b hb).2
      have hab : a < b := by omega
      have := hJ'.2 a (hJ2mem a ha).1 b (hJ2mem b hb).1 hab
      omega
  have e2 : ∑ i ∈ J.filter (fun i => ¬ (i + m ≤ n)), windowSurplus m d (fun _ => s) i =
      ∑ i ∈ (J.filter (fun i => ¬ (i + m ≤ n))).image (fun i => i - (n + 1 - m)),
        windowSurplus m (fun t => d (t + (n + 1 - m))) (fun _ => s) i := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi2 := (hJ2mem i hi).2
    simp only [windowSurplus]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    omega
  have h2 : ∑ i ∈ J.filter (fun i => ¬ (i + m ≤ n)), windowSurplus m d (fun _ => s) i ≤
      packing m (k + m - 1) (fun t => d (t + (n + 1 - m))) (fun _ => s) := by
    rw [e2]
    exact le_packing hm _ _ hmem
  linarith

lemma meanPack_overlap {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable id μ)
    {m : ℕ} (hm : 1 ≤ m) (S : DemandEnv μ) (s : ℝ) (L n : ℕ) (hL : m ≤ L) (hn : m ≤ n + 1) :
    meanPack S m (n + (L - m + 1)) s ≤ meanPack S m n s + meanPack S m L s := by
  have hDm := demand_meas S
  have hDi := demand_integrable hint S
  have hk : L - m + 1 + m - 1 = L := by omega
  have hI1 := pack_integrable hm S.D hDm hDi s (n + (L - m + 1))
  have hI2 := pack_integrable hm S.D hDm hDi s n
  have hI3 := pack_integrable hm (fun k ω => S.D (k + (n + 1 - m)) ω) (fun k => hDm _)
    (fun k => hDi _) s L
  have hshift : ∫ ω, packing m L (fun k => S.D (k + (n + 1 - m)) ω) (fun _ => s) ∂S.P =
      meanPack S m L s := by
    rw [pack_shift_mean hm S s L (n + 1 - m)]
    have := pack_shift_mean hm S s L 0
    simp only [add_zero] at this
    exact this.symm
  have hmono : ∫ ω, packing m (n + (L - m + 1)) (fun k => S.D k ω) (fun _ => s) ∂S.P ≤
      ∫ ω, (packing m n (fun k => S.D k ω) (fun _ => s) +
        packing m L (fun k => S.D (k + (n + 1 - m)) ω) (fun _ => s)) ∂S.P :=
    integral_mono hI1 (hI2.add hI3) fun ω => by
      have := pack_overlap m hm (fun k => S.D k ω) s n (L - m + 1) hn
      rw [hk] at this
      exact this
  rw [integral_add hI2 hI3, hshift] at hmono
  exact hmono

/-- With overlapping blocks the expiry rate is at most the block mean over L - m + 1. -/
lemma W_le_block {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable id μ) {m : ℕ}
    (hm : 1 ≤ m) (S : DemandEnv μ) (s : ℝ) (L : ℕ) (hL : m ≤ L) (W : ℝ)
    (hW : Tendsto (fun n : ℕ => (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) / n)
      atTop (nhds W)) :
    W ≤ meanPack S m L s / ((L - m + 1 : ℕ) : ℝ) := by
  have hW' : Tendsto (fun n : ℕ => meanPack S m n s / n) atTop (nhds W) := hW
  have hk0 : 1 ≤ L - m + 1 := by omega
  have hkpos : (0 : ℝ) < ((L - m + 1 : ℕ) : ℝ) := by exact_mod_cast hk0
  have hkL : ((L - m + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast (show L - m + 1 ≤ L by omega)
  have hJ : ∀ J : ℕ, meanPack S m (L + J * (L - m + 1)) s ≤ (J + 1) * meanPack S m L s := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      have h1 := meanPack_overlap hint hm S s L (L + J * (L - m + 1)) hL (by omega)
      rw [show L + (J + 1) * (L - m + 1) = L + J * (L - m + 1) + (L - m + 1) by ring]
      push_cast
      linarith
  have haL := meanPack_nonneg hm S L s
  have hsub : Tendsto (fun J : ℕ => meanPack S m (L + J * (L - m + 1)) s /
      ((L + J * (L - m + 1) : ℕ) : ℝ)) atTop (nhds W) :=
    hW'.comp (tendsto_atTop_atTop.2 fun N => ⟨N, fun J hJ => by nlinarith⟩)
  refine le_of_tendsto' hsub fun J => ?_
  have hden : (0 : ℝ) < ((L + J * (L - m + 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < L + J * (L - m + 1) by omega)
  rw [div_le_div_iff₀ hden hkpos]
  have h1 := hJ J
  have h2 : ((J : ℝ) + 1) * ((L - m + 1 : ℕ) : ℝ) ≤ ((L + J * (L - m + 1) : ℕ) : ℝ) := by
    have e : ((L + J * (L - m + 1) : ℕ) : ℝ) = (L : ℝ) + (J : ℝ) * ((L - m + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul]
    rw [e]
    linarith
  calc meanPack S m (L + J * (L - m + 1)) s * ((L - m + 1 : ℕ) : ℝ)
      ≤ ((J : ℝ) + 1) * meanPack S m L s * ((L - m + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hkpos.le
    _ = meanPack S m L s * (((J : ℝ) + 1) * ((L - m + 1 : ℕ) : ℝ)) := by ring
    _ ≤ meanPack S m L s * ((L + J * (L - m + 1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left h2 haL

/-- The integral that produces the factor 1 - e^(-r). -/
lemma phi_integral_r (A c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r) :
    ENNReal.ofReal ((1 - Real.exp (-r)) * A - c * r) ≤
      ∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (if 0 < u then max 0 (A - c / u) else 0) := by
  have ha0 : 0 < Real.exp (-r) := Real.exp_pos _
  have ha1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hcont : ContinuousOn (fun u : ℝ => A - c / u) (Set.uIcc (Real.exp (-r)) 1) := by
    refine continuousOn_const.sub (continuousOn_const.div continuousOn_id fun x hx => ?_)
    rw [Set.uIcc_of_le ha1.le] at hx
    exact (lt_of_lt_of_le ha0 hx.1).ne'
  have hii : IntervalIntegrable (fun u : ℝ => A - c / u) volume (Real.exp (-r)) 1 :=
    hcont.intervalIntegrable
  have hinv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume (Real.exp (-r)) 1 := by
    refine (continuousOn_inv₀.mono fun x hx => ?_).intervalIntegrable
    rw [Set.uIcc_of_le ha1.le] at hx
    exact (lt_of_lt_of_le ha0 hx.1).ne'
  have hval : ∫ u in (Real.exp (-r))..1, (A - c / u) = (1 - Real.exp (-r)) * A - c * r := by
    have e1 : (fun u : ℝ => A - c / u) = fun u => A - c * u⁻¹ := by
      funext u
      rw [div_eq_mul_inv]
    rw [e1, intervalIntegral.integral_sub intervalIntegrable_const (hinv.const_mul c),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_inv_of_pos ha0 one_pos]
    have e2 : Real.log (1 / Real.exp (-r)) = r := by
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    rw [e2, smul_eq_mul]
    try ring
  have hint : IntegrableOn (fun u : ℝ => A - c / u) (Set.Ioc (Real.exp (-r)) 1) := hii.1
  have hcont2 : ContinuousOn (fun u : ℝ => max 0 (A - c / u)) (Set.uIcc (Real.exp (-r)) 1) :=
    continuous_max.comp_continuousOn (continuousOn_const.prodMk hcont)
  have hint2 : IntegrableOn (fun u : ℝ => max 0 (A - c / u)) (Set.Ioc (Real.exp (-r)) 1) :=
    (hcont2.intervalIntegrable (μ := volume)).1
  calc ENNReal.ofReal ((1 - Real.exp (-r)) * A - c * r)
      = ENNReal.ofReal (∫ u in Set.Ioc (Real.exp (-r)) 1, (A - c / u)) := by
        rw [← intervalIntegral.integral_of_le ha1.le, hval]
    _ ≤ ENNReal.ofReal (∫ u in Set.Ioc (Real.exp (-r)) 1, max 0 (A - c / u)) :=
        ENNReal.ofReal_le_ofReal (setIntegral_mono hint hint2 fun u => le_max_right _ _)
    _ = ∫⁻ u in Set.Ioc (Real.exp (-r)) 1, ENNReal.ofReal (max 0 (A - c / u)) :=
        ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun u => le_max_left _ _)
    _ ≤ ∫⁻ u in Set.Ioc (Real.exp (-r)) 1,
          ENNReal.ofReal (if 0 < u then max 0 (A - c / u) else 0) := by
        refine setLIntegral_mono' measurableSet_Ioc fun u hu => le_of_eq ?_
        rw [if_pos (lt_trans ha0 hu.1)]
    _ ≤ ∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (if 0 < u then max 0 (A - c / u) else 0) :=
        lintegral_mono_set (Set.Ioc_subset_Ioc_left ha0.le)

lemma meanPack_env {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m)
    (S S' : DemandEnv μ) (s : ℝ) (L : ℕ) : meanPack S' m L s = meanPack S m L s := by
  have h1 := pack_shift_mean hm S s L 0
  have h2 := pack_shift_mean hm S' s L 0
  simp only [add_zero] at h1 h2
  unfold meanPack
  rw [h1, h2]

/-- Lower bound on the expected cost of any policy over n periods, block version. -/
lemma period_bound_block {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (π : Policy S) (L n : ℕ) (hL : m ≤ L) (hn : 1 ≤ n)
    (Jstar : ℝ) (hJ : ∀ s, 0 ≤ s → s ≤ nvTarget μ h p →
      Jstar ≤ mismatch μ h p s + w / ((L - m + 1 : ℕ) : ℝ) * meanPack S m L s) :
    ENNReal.ofReal (n * (nvCost μ h p + (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
        (Jstar - nvCost μ h p)) - 3 * w * L * (L * nvTarget μ h p)) ≤
      ∫⁻ ω, ∑ t ∈ Finset.range n,
        ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P := by
  obtain ⟨hz0, -, -⟩ := nvTarget_spec μ hμ hh hp
  have hB0 : 0 ≤ nvCost μ h p := nvCost_nonneg μ hh.le hp.le
  have hL1 : 1 ≤ L := le_trans hm hL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hYm : ∀ t, Measurable
      (fun ω => stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) :=
    fun t => (meas_stock S π m t).mono (S.𝓕.le t) le_rfl
  -- split the cost of each period
  have hsplit : ∀ ω, ∑ t ∈ Finset.range n,
      ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) =
      ∑ t ∈ Finset.range n, ENNReal.ofReal (lossAt h p
          (stockAfterOrder m (fun j => S.D j ω) (fun j => π.y j ω) t) (S.D t ω)) +
        ENNReal.ofReal (w * ∑ t ∈ Finset.range n,
          expiry m (fun k => S.D k ω) (fun k => π.y k ω) t) := by
    intro ω
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun t _ =>
      mul_nonneg hw (expiry_nonneg m _ _ t), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact ENNReal.ofReal_add (lossAt_nonneg hh.le hp.le _ _)
      (mul_nonneg hw (expiry_nonneg m _ _ t))
  have hper : ∀ t, ∫⁻ ω, ENNReal.ofReal (lossAt h p
      (stockAfterOrder m (fun j => S.D j ω) (fun j => π.y j ω) t) (S.D t ω)) ∂S.P =
      ∫⁻ ω, ENNReal.ofReal (mismatch μ h p
        (stockAfterOrder m (fun j => S.D j ω) (fun j => π.y j ω) t)) ∂S.P := by
    intro t
    have hind : IndepFun (fun ω => stockAfterOrder m (fun j => S.D j ω) (fun j => π.y j ω) t)
        (S.D t) S.P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left (S.indep t).symm (meas_stock S π m t).comap_le
    have hG : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (lossAt h p q.1 q.2)) :=
      (lossAt_meas2 h p).ennreal_ofReal
    have h1 := lintegral_indep (hYm t) (demand_meas S t) hind _ hG
    rw [S.law t] at h1
    refine h1.trans (lintegral_congr fun ω => ?_)
    exact mismatch_lintegral μ hint hh.le hp.le _
  have hT : ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (mismatch μ h p
        (stockAfterOrder m (fun j => S.D j ω) (fun j => π.y j ω) t)) ∂S.P +
      ∫⁻ ω, ENNReal.ofReal (w * ∑ t ∈ Finset.range n,
        expiry m (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P ≤
      ∫⁻ ω, ∑ t ∈ Finset.range n,
        ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P := by
    rw [lintegral_congr fun ω => hsplit ω]
    refine le_trans ?_ (le_lintegral_add _ _)
    gcongr
    calc ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (mismatch μ h p
          (stockAfterOrder m (fun j => S.D j ω) (fun j => π.y j ω) t)) ∂S.P
        = ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (lossAt h p
            (stockAfterOrder m (fun j => S.D j ω) (fun j => π.y j ω) t) (S.D t ω)) ∂S.P :=
          Finset.sum_congr rfl fun t _ => (hper t).symm
      _ ≤ _ := sum_lintegral_le S.P _ _
  by_cases hTtop : ∫⁻ ω, ∑ t ∈ Finset.range n,
      ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P = ⊤
  · rw [hTtop]
    exact le_top
  have hXt : ∫⁻ ω, ENNReal.ofReal (w * ∑ t ∈ Finset.range n,
      expiry m (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P ≠ ⊤ :=
    ne_top_of_le_ne_top hTtop (le_trans le_add_self hT)
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ≥0∞, X = ∫⁻ ω, ENNReal.ofReal (w * ∑ t ∈ Finset.range n,
      expiry m (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P := ⟨_, rfl⟩
  rw [← hXdef] at hXt hT
  -- the average law of the stock
  obtain ⟨ν, hν⟩ : ∃ ν : Measure ℝ, ν = (n : ℝ≥0∞)⁻¹ • ∑ t ∈ Finset.range n,
      S.P.map (fun ω => stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) :=
    ⟨_, rfl⟩
  have hνapp : ∀ A : Set ℝ, MeasurableSet A → ν A = (n : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range n,
      S.P ((fun ω => stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) ⁻¹' A) := by
    intro A hA
    rw [hν, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun t _ => Measure.map_apply (hYm t) hA
  have hνint : ∀ f : ℝ → ℝ≥0∞, Measurable f → ∫⁻ y, f y ∂ν = (n : ℝ≥0∞)⁻¹ *
      ∑ t ∈ Finset.range n,
        ∫⁻ ω, f (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P := by
    intro f hf
    rw [hν, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun t _ => lintegral_map hf (hYm t)
  have hνprob : IsProbabilityMeasure ν := by
    constructor
    rw [hνapp _ MeasurableSet.univ]
    simp only [Set.preimage_univ, measure_univ, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel hn0 hnt
  have hF : ∀ s : ℝ, (ν (Set.Ici s)).toReal =
      (∑ t ∈ Finset.range n, (tailP S π m s t).toReal) / n := by
    intro s
    rw [hνapp _ measurableSet_Ici, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun t _ => measure_ne_top _ _, div_eq_inv_mul]
    rfl
  have hFanti : Antitone (fun y : ℝ => (ν (Set.Ici y)).toReal) := fun a b hab =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ici_subset_Ici.2 hab))
  -- the covering bound, in real numbers
  have hkpos : (0 : ℝ) < ((L - m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < L - m + 1 by omega)
  have hcovB : ∀ s, 0 ≤ s → s ≤ nvTarget μ h p →
      w / ((L - m + 1 : ℕ) : ℝ) * meanPack S m L s * (ν (Set.Ici s)).toReal ≤
      L / ((L - m + 1 : ℕ) : ℝ) * (X.toReal / n + 3 * w * L * (L * nvTarget μ h p) / n) := by
    intro s hs hsz
    have hFnn : 0 ≤ (ν (Set.Ici s)).toReal := ENNReal.toReal_nonneg
    rcases hw.lt_or_eq with hwpos | hw0
    swap
    · rw [← hw0]
      simp only [zero_div, zero_mul, mul_zero, add_zero]
      positivity
    obtain ⟨X', hX'⟩ : ∃ X' : ℝ≥0∞, X' = ∫⁻ ω, ENNReal.ofReal (∑ t ∈ Finset.range n,
        expiry m (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P := ⟨_, rfl⟩
    have hXX : X = ENNReal.ofReal w * X' := by
      rw [hXdef, hX', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      funext ω
      exact ENNReal.ofReal_mul hw
    have hX't : X' ≠ ⊤ := by
      intro htop
      apply hXt
      rw [hXX, htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hwpos).ne']
    have hcov := nonstat_cover hμ S π m hm s L n hL1
    rw [← hX'] at hcov
    have hF2 : Measurable (fun c : ℕ → ℝ => packing m L c (fun _ => s)) :=
      pack_meas hm (fun j (c : ℕ → ℝ) => c j) (fun j => measurable_pi_apply j) s L
    have hX0 : Measurable (fun ω (k : ℕ) => S.D (k + 0) ω) :=
      measurable_pi_lambda _ fun k => demand_meas S (k + 0)
    have hα : ∫⁻ c, ENNReal.ofReal (packing m L c (fun _ => s))
        ∂(Measure.infinitePi fun _ : ℕ => μ) = ENNReal.ofReal (meanPack S m L s) := by
      unfold meanPack
      rw [ofReal_integral_eq_lintegral_ofReal
        (pack_integrable hm S.D (demand_meas S) (demand_integrable hint S) s L)
        (ae_of_all _ fun ω => pack_nonneg hm _ s L), ← demand_law_shift S 0,
        lintegral_map hF2.ennreal_ofReal hX0]
      simp only [add_zero]
    rw [hα] at hcov
    have hsp := tail_split S π m s L n hL1
    have hE : ENNReal.ofReal (meanPack S m L s) * ∑ t ∈ Finset.range n, tailP S π m s t ≤
        (L : ℝ≥0∞) * X' + ENNReal.ofReal (meanPack S m L s) * (3 * L) := by
      calc ENNReal.ofReal (meanPack S m L s) * ∑ t ∈ Finset.range n, tailP S π m s t
          ≤ ENNReal.ofReal (meanPack S m L s) *
              (∑ t ∈ Finset.Ico L ((n / L - 1) * L), tailP S π m s t + 3 * L) := by
            gcongr
        _ = ENNReal.ofReal (meanPack S m L s) *
              ∑ t ∈ Finset.Ico L ((n / L - 1) * L), tailP S π m s t +
            ENNReal.ofReal (meanPack S m L s) * (3 * L) := mul_add _ _ _
        _ ≤ (L : ℝ≥0∞) * X' + ENNReal.ofReal (meanPack S m L s) * (3 * L) := by
            gcongr
    have h3L : (3 : ℝ≥0∞) * L ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.natCast_ne_top L)
    have hLX : (L : ℝ≥0∞) * X' ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top L) hX't
    have haX : ENNReal.ofReal (meanPack S m L s) * (3 * L) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top h3L
    have hR0 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hLX, haX⟩) hE
    have ha0 := meanPack_nonneg hm S L s
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha0,
      ENNReal.toReal_sum (f := fun t => tailP S π m s t) fun t _ => measure_ne_top _ _,
      ENNReal.toReal_add hLX haX,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal ha0,
      ENNReal.toReal_mul, ENNReal.toReal_natCast] at hR0
    have hR : meanPack S m L s * ∑ t ∈ Finset.range n, (tailP S π m s t).toReal ≤
        L * X'.toReal + meanPack S m L s * (3 * L) := by
      simpa using hR0
    have haL : meanPack S m L s ≤ L * s := by
      unfold meanPack
      have h1 : ∫ ω, packing m L (fun k => S.D k ω) (fun _ => s) ∂S.P ≤
          ∫ _ : S.Ω, (L : ℝ) * s ∂S.P :=
        integral_mono_ae (pack_integrable hm S.D (demand_meas S) (demand_integrable hint S) s L)
          (integrable_const _) (by
            filter_upwards [demand_ae_nonneg hμ S] with ω hω
            refine (pack_upper hm _ s L).trans ?_
            calc ∑ i ∈ Finset.range L, max 0 (windowSurplus m (fun k => S.D k ω) (fun _ => s) i)
                ≤ ∑ i ∈ Finset.range L, s :=
                  Finset.sum_le_sum fun i _ => max_le hs (by
                    simp only [windowSurplus]
                    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range m) => hω (i + j)
                    linarith)
              _ = L * s := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      rw [integral_const] at h1
      simpa using h1
    have hP0 : 0 ≤ ∑ t ∈ Finset.range n, (tailP S π m s t).toReal :=
      Finset.sum_nonneg fun t _ => ENNReal.toReal_nonneg
    have hPn : ∑ t ∈ Finset.range n, (tailP S π m s t).toReal ≤ n := by
      calc ∑ t ∈ Finset.range n, (tailP S π m s t).toReal ≤ ∑ t ∈ Finset.range n, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => ENNReal.toReal_le_of_le_ofReal zero_le_one
              (by rw [ENNReal.ofReal_one]; exact prob_le_one)
        _ = n := by simp
    have hXr : X.toReal = w * X'.toReal := by
      rw [hXX, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw]
    have hLz : meanPack S m L s ≤ L * nvTarget μ h p :=
      haL.trans (mul_le_mul_of_nonneg_left hsz (Nat.cast_nonneg L))
    have key : w * (meanPack S m L s * ∑ t ∈ Finset.range n, (tailP S π m s t).toReal) ≤
        L * X.toReal + 3 * w * L * (L * nvTarget μ h p) := by
      rw [hXr]
      have h1 := mul_le_mul_of_nonneg_left hR hw
      nlinarith [mul_le_mul_of_nonneg_left hLz (show 0 ≤ 3 * w * L by positivity)]
    rw [hF s]
    have e1 : w / ((L - m + 1 : ℕ) : ℝ) * meanPack S m L s *
        ((∑ t ∈ Finset.range n, (tailP S π m s t).toReal) / n) =
        (w * (meanPack S m L s * ∑ t ∈ Finset.range n, (tailP S π m s t).toReal)) /
          (((L - m + 1 : ℕ) : ℝ) * n) := by
      field_simp
    have e2 : L / ((L - m + 1 : ℕ) : ℝ) * (X.toReal / n + 3 * w * L * (L * nvTarget μ h p) / n) =
        L * (X.toReal + 3 * w * L * (L * nvTarget μ h p)) /
          (((L - m + 1 : ℕ) : ℝ) * n) := by
      field_simp
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have hT0 : 0 ≤ 3 * w * L * (L * nvTarget μ h p) := by positivity
    nlinarith [key, mul_le_mul_of_nonneg_right hL1' hT0]
  -- the comparison function
  have hX0 : 0 ≤ X.toReal := ENNReal.toReal_nonneg
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = L / ((L - m + 1 : ℕ) : ℝ) *
      (X.toReal / n + 3 * w * L * (L * nvTarget μ h p) / n) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ → ℝ, φ = fun u => if 0 < u then
      max 0 (Jstar - nvCost μ h p - c / u) else 0 := ⟨_, rfl⟩
  have hφ0 : ∀ u, 0 ≤ φ u := by
    intro u
    rw [hφdef]
    simp only
    split_ifs
    · exact le_max_left _ _
    · exact le_refl 0
  have hφmono : Monotone φ := by
    intro u v huv
    rw [hφdef]
    simp only
    by_cases hu : 0 < u
    · rw [if_pos hu, if_pos (lt_of_lt_of_le hu huv)]
      refine max_le_max le_rfl ?_
      have : c / v ≤ c / u := div_le_div_of_nonneg_left hc0 hu huv
      linarith
    · rw [if_neg hu]
      split_ifs
      · exact le_max_left _ _
      · exact le_refl 0
  -- pointwise comparison with the newsvendor cost
  have hpt : ∀ y, 0 ≤ y → nvCost μ h p + φ (ν (Set.Ici y)).toReal ≤ mismatch μ h p y := by
    intro y hy
    have hBg := nvCost_le_mismatch μ hμ hint hh hp y
    by_cases hpos : 0 < (ν (Set.Ici y)).toReal
    · rw [hφdef]
      simp only
      rw [if_pos hpos]
      suffices hmain : Jstar - nvCost μ h p - c / (ν (Set.Ici y)).toReal ≤
          mismatch μ h p y - nvCost μ h p by
        have := max_le (sub_nonneg.2 hBg) hmain
        linarith
      rcases le_total y (nvTarget μ h p) with hyz | hzy
      · have h1 := hcovB y hy hyz
        rw [← hcdef] at h1
        have h3 : w / ((L - m + 1 : ℕ) : ℝ) * meanPack S m L y ≤ c / (ν (Set.Ici y)).toReal := by
          rw [le_div_iff₀ hpos]
          exact h1
        have h4 := hJ y hy hyz
        linarith
      · have hFz : (ν (Set.Ici y)).toReal ≤ (ν (Set.Ici (nvTarget μ h p))).toReal := hFanti hzy
        have hposz : 0 < (ν (Set.Ici (nvTarget μ h p))).toReal := lt_of_lt_of_le hpos hFz
        have h1 := hcovB (nvTarget μ h p) hz0 le_rfl
        rw [← hcdef] at h1
        have h2 : w / ((L - m + 1 : ℕ) : ℝ) * meanPack S m L (nvTarget μ h p) ≤
            c / (ν (Set.Ici (nvTarget μ h p))).toReal := by
          rw [le_div_iff₀ hposz]
          exact h1
        have h3 : c / (ν (Set.Ici (nvTarget μ h p))).toReal ≤ c / (ν (Set.Ici y)).toReal :=
          div_le_div_of_nonneg_left hc0 hpos hFz
        have h4 := hJ (nvTarget μ h p) hz0 le_rfl
        have h5 : mismatch μ h p (nvTarget μ h p) = nvCost μ h p := rfl
        linarith
    · rw [hφdef]
      simp only
      rw [if_neg hpos, add_zero]
      exact hBg
  -- the sum over periods of the newsvendor comparison
  have hFm : Measurable (fun y : ℝ => (ν (Set.Ici y)).toReal) := hFanti.measurable
  have hcomp : Measurable (fun y => ENNReal.ofReal (φ (ν (Set.Ici y)).toReal)) :=
    (hφmono.measurable.comp hFm).ennreal_ofReal
  have hterm : ∀ t, ENNReal.ofReal (nvCost μ h p) + ∫⁻ ω, ENNReal.ofReal
      (φ (ν (Set.Ici (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t))).toReal)
        ∂S.P ≤
      ∫⁻ ω, ENNReal.ofReal (mismatch μ h p
        (stockAfterOrder m (fun j => S.D j ω) (fun j => π.y j ω) t)) ∂S.P := by
    intro t
    calc ENNReal.ofReal (nvCost μ h p) + ∫⁻ ω, ENNReal.ofReal
          (φ (ν (Set.Ici (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t))).toReal)
            ∂S.P
        = ∫⁻ ω, (ENNReal.ofReal (nvCost μ h p) + ENNReal.ofReal
            (φ (ν (Set.Ici (stockAfterOrder m (fun k => S.D k ω)
              (fun k => π.y k ω) t))).toReal)) ∂S.P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono fun ω => by
          rw [← ENNReal.ofReal_add hB0 (hφ0 _)]
          exact ENNReal.ofReal_le_ofReal (hpt _ (stock_nonneg m _ _ t))
  have hmix : ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal
      (φ (ν (Set.Ici (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t))).toReal) ∂S.P =
      (n : ℝ≥0∞) * ∫⁻ y, ENNReal.ofReal (φ (ν (Set.Ici y)).toReal) ∂ν := by
    rw [hνint _ hcomp, ← mul_assoc, ENNReal.mul_inv_cancel hn0 hnt, one_mul]
  have hr : (0 : ℝ) < ((L - m + 1 : ℕ) : ℝ) / L := div_pos hkpos hLpos
  have hphi : ENNReal.ofReal ((1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
      (Jstar - nvCost μ h p) - c * (((L - m + 1 : ℕ) : ℝ) / L)) ≤
      ∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (φ u) := by
    rw [hφdef]
    exact phi_integral_r (Jstar - nvCost μ h p) c _ hc0 hr
  have hsumG : (n : ℝ≥0∞) * ENNReal.ofReal (nvCost μ h p) +
      (n : ℝ≥0∞) * ENNReal.ofReal ((1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
        (Jstar - nvCost μ h p) - c * (((L - m + 1 : ℕ) : ℝ) / L)) ≤
      ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (mismatch μ h p
        (stockAfterOrder m (fun j => S.D j ω) (fun j => π.y j ω) t)) ∂S.P := by
    calc (n : ℝ≥0∞) * ENNReal.ofReal (nvCost μ h p) +
          (n : ℝ≥0∞) * ENNReal.ofReal ((1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
            (Jstar - nvCost μ h p) - c * (((L - m + 1 : ℕ) : ℝ) / L))
        ≤ (n : ℝ≥0∞) * ENNReal.ofReal (nvCost μ h p) +
            (n : ℝ≥0∞) * ∫⁻ y, ENNReal.ofReal (φ (ν (Set.Ici y)).toReal) ∂ν := by
          gcongr
          exact hphi.trans (dominance ν φ hφmono hφ0)
      _ = ∑ t ∈ Finset.range n, (ENNReal.ofReal (nvCost μ h p) + ∫⁻ ω, ENNReal.ofReal
            (φ (ν (Set.Ici (stockAfterOrder m (fun k => S.D k ω)
              (fun k => π.y k ω) t))).toReal) ∂S.P) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hmix]
      _ ≤ _ := Finset.sum_le_sum fun t _ => hterm t
  -- assemble
  have hreal : (n : ℝ) * (nvCost μ h p + (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
      (Jstar - nvCost μ h p)) - 3 * w * L * (L * nvTarget μ h p) =
      n * nvCost μ h p + n * ((1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
        (Jstar - nvCost μ h p) - c * (((L - m + 1 : ℕ) : ℝ) / L)) + X.toReal := by
    rw [hcdef]
    field_simp
    ring
  rw [hreal]
  calc ENNReal.ofReal (n * nvCost μ h p + n * ((1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
        (Jstar - nvCost μ h p) - c * (((L - m + 1 : ℕ) : ℝ) / L)) + X.toReal)
      ≤ ENNReal.ofReal (n * nvCost μ h p) +
          ENNReal.ofReal (n * ((1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
            (Jstar - nvCost μ h p) - c * (((L - m + 1 : ℕ) : ℝ) / L))) +
          ENNReal.ofReal X.toReal :=
        (ENNReal.ofReal_add_le).trans (add_le_add ENNReal.ofReal_add_le le_rfl)
    _ = (n : ℝ≥0∞) * ENNReal.ofReal (nvCost μ h p) +
          (n : ℝ≥0∞) * ENNReal.ofReal ((1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
            (Jstar - nvCost μ h p) - c * (((L - m + 1 : ℕ) : ℝ) / L)) + X := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_mul (Nat.cast_nonneg n),
          ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hXt]
    _ ≤ _ := le_trans (add_le_add hsumG le_rfl) hT

/-- Every policy pays at least the block guarantee's share of the gap. -/
lemma policy_bound_block (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (π : Policy S) (L : ℕ) (hL : m ≤ L) (Jstar : ℝ)
    (hJ : ∀ s, 0 ≤ s → s ≤ nvTarget μ h p →
      Jstar ≤ mismatch μ h p s + w / ((L - m + 1 : ℕ) : ℝ) * meanPack S m L s) :
    ENNReal.ofReal (nvCost μ h p + (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
      (Jstar - nvCost μ h p)) ≤ avgCost S m h p w π.y := by
  obtain ⟨hz0, -, -⟩ := nvTarget_spec μ hμ hh hp
  have hL1 : 1 ≤ L := le_trans hm hL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hK0 : 0 ≤ 3 * w * L * (L * nvTarget μ h p) := by positivity
  have hstep : ∀ N : ℕ, 1 ≤ N → ENNReal.ofReal (nvCost μ h p +
      (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) * (Jstar - nvCost μ h p) -
      3 * w * L * (L * nvTarget μ h p) / N) ≤ avgCost S m h p w π.y := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    unfold avgCost
    refine le_limsup_of_frequently_le (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn1 : 1 ≤ n := le_trans hN hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    have hpb := period_bound_block hμ hint m hm hh hp hw S π L n hL hn1 Jstar hJ
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hq : 3 * w * L * (L * nvTarget μ h p) / n ≤ 3 * w * L * (L * nvTarget μ h p) / N :=
      div_le_div_of_nonneg_left hK0 hNpos hNn
    have e : (n : ℝ) * (nvCost μ h p + (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
        (Jstar - nvCost μ h p)) - 3 * w * L * (L * nvTarget μ h p) =
        n * (nvCost μ h p + (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
          (Jstar - nvCost μ h p) - 3 * w * L * (L * nvTarget μ h p) / n) := by
      field_simp
    rw [e] at hpb
    calc ENNReal.ofReal (nvCost μ h p +
          (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) * (Jstar - nvCost μ h p) -
          3 * w * L * (L * nvTarget μ h p) / N)
        ≤ ENNReal.ofReal (nvCost μ h p +
            (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) * (Jstar - nvCost μ h p) -
            3 * w * L * (L * nvTarget μ h p) / n) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (n * (nvCost μ h p +
            (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) * (Jstar - nvCost μ h p) -
            3 * w * L * (L * nvTarget μ h p) / n)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
            ← mul_assoc (n : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hn0 hnt, one_mul]
      _ ≤ _ := by gcongr
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (nvCost μ h p +
      (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) * (Jstar - nvCost μ h p) -
      3 * w * L * (L * nvTarget μ h p) / N)) atTop
      (nhds (ENNReal.ofReal (nvCost μ h p +
        (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) * (Jstar - nvCost μ h p)))) := by
    apply ENNReal.tendsto_ofReal
    have h1 : Tendsto (fun N : ℕ => 3 * w * L * (L * nvTarget μ h p) / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    simpa using tendsto_const_nhds.sub h1
  exact le_of_tendsto hlim (eventually_atTop.2 ⟨1, hstep⟩)

end OneLevelAux

open OneLevelAux in
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w)
    (S : DemandEnv μ) (L : ℕ) (hL : m ≤ L) :
    (∀ s ∈ Set.Icc 0 (nvTarget μ h p),
        avgCost S m h p w (fun _ _ => s) ≤ ENNReal.ofReal (blockObjective S m L h p w s)) ∧
      ENNReal.ofReal (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
          ENNReal.ofReal
            (sInf (blockObjective S m L h p w '' Set.Icc 0 (nvTarget μ h p)) - nvCost μ h p)
        ≤ optCost μ m h p w - ENNReal.ofReal (nvCost μ h p) ∧
      ∀ s₀ ∈ Set.Icc 0 (nvTarget μ h p),
        (∀ s ∈ Set.Icc 0 (nvTarget μ h p),
          blockObjective S m L h p w s₀ ≤ blockObjective S m L h p w s) →
        ENNReal.ofReal (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
            (avgCost S m h p w (fun _ _ => s₀) - ENNReal.ofReal (nvCost μ h p))
          ≤ optCost μ m h p w - ENNReal.ofReal (nvCost μ h p) := by
  obtain ⟨hz0, -, -⟩ := nvTarget_spec μ hμ hh hp
  have hB0 : 0 ≤ nvCost μ h p := nvCost_nonneg μ hh.le hp.le
  have hL1 : 1 ≤ L := le_trans hm hL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hkpos : (0 : ℝ) < ((L - m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < L - m + 1 by omega)
  have he : 0 ≤ 1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L)) := by
    have h1 : 0 < ((L - m + 1 : ℕ) : ℝ) / L := div_pos hkpos hLpos
    have h2 : Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    linarith
  have part1 : ∀ s ∈ Set.Icc 0 (nvTarget μ h p),
      avgCost S m h p w (fun _ _ => s) ≤ ENNReal.ofReal (blockObjective S m L h p w s) := by
    intro s hs
    obtain ⟨W, hW, hc⟩ := base_stock_average_cost μ hμ hint m hm h p w hh hp hw S s hs.1
    rw [hc]
    apply ENNReal.ofReal_le_ofReal
    have hWb := W_le_block hint hm S s L hL W hW
    have h1 : W * ((L - m + 1 : ℕ) : ℝ) ≤ meanPack S m L s := (le_div_iff₀ hkpos).1 hWb
    have h2 : w * W ≤ w / ((L - m + 1 : ℕ) : ℝ) * meanPack S m L s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hkpos]
      have := mul_le_mul_of_nonneg_left h1 hw
      linarith
    show mismatch μ h p s + w * W ≤
      mismatch μ h p s + w / ((L - m + 1 : ℕ) : ℝ) * meanPack S m L s
    linarith
  have hobj0 : ∀ s, 0 ≤ blockObjective S m L h p w s := by
    intro s
    show 0 ≤ mismatch μ h p s + w / ((L - m + 1 : ℕ) : ℝ) * meanPack S m L s
    have h1 := le_trans hB0 (nvCost_le_mismatch μ hμ hint hh hp s)
    have h2 := meanPack_nonneg hm S L s
    positivity
  have hne : (blockObjective S m L h p w '' Set.Icc 0 (nvTarget μ h p)).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, hz0⟩, rfl⟩⟩
  have hbdd : BddBelow (blockObjective S m L h p w '' Set.Icc 0 (nvTarget μ h p)) := by
    refine ⟨0, ?_⟩
    rintro x ⟨s, _, rfl⟩
    exact hobj0 s
  have hJ : ∀ s, 0 ≤ s → s ≤ nvTarget μ h p →
      sInf (blockObjective S m L h p w '' Set.Icc 0 (nvTarget μ h p)) ≤
        mismatch μ h p s + w / ((L - m + 1 : ℕ) : ℝ) * meanPack S m L s := fun s hs hsz =>
    csInf_le hbdd ⟨s, ⟨hs, hsz⟩, rfl⟩
  have part2 : ENNReal.ofReal (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
      ENNReal.ofReal
        (sInf (blockObjective S m L h p w '' Set.Icc 0 (nvTarget μ h p)) - nvCost μ h p)
      ≤ optCost μ m h p w - ENNReal.ofReal (nvCost μ h p) := by
    have hle : ENNReal.ofReal (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
        ENNReal.ofReal
          (sInf (blockObjective S m L h p w '' Set.Icc 0 (nvTarget μ h p)) - nvCost μ h p) +
        ENNReal.ofReal (nvCost μ h p) ≤ optCost μ m h p w := by
      refine le_iInf₂ fun S' π => ?_
      have hpb := policy_bound_block μ hμ hint m hm h p w hh hp hw S' π L hL
        (sInf (blockObjective S m L h p w '' Set.Icc 0 (nvTarget μ h p))) (fun s hs hsz => by
          rw [meanPack_env hm S S' s L]
          exact hJ s hs hsz)
      rcases le_or_gt (sInf (blockObjective S m L h p w '' Set.Icc 0 (nvTarget μ h p)))
        (nvCost μ h p) with h1 | h1
      · rw [ENNReal.ofReal_of_nonpos (p := sInf (blockObjective S m L h p w ''
          Set.Icc 0 (nvTarget μ h p)) - nvCost μ h p) (by linarith), mul_zero, zero_add]
        exact (newsvendor_lower_bound μ hμ hint m hm h p w hh hp hw).trans (iInf₂_le S' π)
      · rw [← ENNReal.ofReal_mul he, ← ENNReal.ofReal_add (mul_nonneg he (by linarith)) hB0]
        refine le_trans (le_of_eq ?_) hpb
        congr 1
        ring
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hle
  refine ⟨part1, part2, fun s₀ hs₀ hmin => ?_⟩
  have hJ0 : blockObjective S m L h p w s₀ ≤
      sInf (blockObjective S m L h p w '' Set.Icc 0 (nvTarget μ h p)) := by
    refine le_csInf hne ?_
    rintro x ⟨s, hs, rfl⟩
    exact hmin s hs
  have h1 := part1 s₀ hs₀
  calc ENNReal.ofReal (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
        (avgCost S m h p w (fun _ _ => s₀) - ENNReal.ofReal (nvCost μ h p))
      ≤ ENNReal.ofReal (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
          (ENNReal.ofReal (blockObjective S m L h p w s₀) - ENNReal.ofReal (nvCost μ h p)) := by
        gcongr
    _ = ENNReal.ofReal (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
          ENNReal.ofReal (blockObjective S m L h p w s₀ - nvCost μ h p) := by
        rw [ENNReal.ofReal_sub _ hB0]
    _ ≤ ENNReal.ofReal (1 - Real.exp (-(((L - m + 1 : ℕ) : ℝ) / L))) *
          ENNReal.ofReal
            (sInf (blockObjective S m L h p w '' Set.Icc 0 (nvTarget μ h p)) - nvCost μ h p) := by
        gcongr
    _ ≤ _ := part2
