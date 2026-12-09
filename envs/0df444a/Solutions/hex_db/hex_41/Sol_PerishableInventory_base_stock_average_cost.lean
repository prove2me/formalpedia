-- Prove2me | solution 1 for PerishableInventory.base_stock_average_cost
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-11-25T03:11:49.062076+00:00
-- url     : https://prove2.me/submissions/35fcc9e3-edf3-48ca-9f56-a9b247bcbd30

import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Mathlib.Analysis.Subadditive
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion
import Theorems.hex_44.hex_c6.Thm_PerishableInventory_fifo_expiry_eq_packing

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

namespace BaseStockAvgAux

/-! ### Packing values -/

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

/-- Collections in two successive blocks combine into a collection on their union. -/
lemma packing_superadd {m : ℕ} (hm : 1 ≤ m) (c : ℕ → ℝ) (s : ℝ) (n k : ℕ) :
    packing m n c (fun _ => s) + packing m k (fun t => c (t + n)) (fun _ => s) ≤
      packing m (n + k) c (fun _ => s) := by
  obtain ⟨J1, hJ1, e1⟩ := packing_attained m n hm c (fun _ => s)
  obtain ⟨J2, hJ2, e2⟩ := packing_attained m k hm (fun t => c (t + n)) (fun _ => s)
  have hJ1' : (∀ i ∈ J1, i + m ≤ n) ∧ ∀ i ∈ J1, ∀ j ∈ J1, i < j → i + m ≤ j := hJ1
  have hJ2' : (∀ i ∈ J2, i + m ≤ k) ∧ ∀ i ∈ J2, ∀ j ∈ J2, i < j → i + m ≤ j := hJ2
  set J2s := J2.map (addRightEmbedding n) with hJ2s
  have hmem2 : ∀ j, j ∈ J2s ↔ ∃ a ∈ J2, a + n = j := by
    intro j
    rw [hJ2s, Finset.mem_map]
    simp only [addRightEmbedding_apply]
  have hdisj : Disjoint J1 J2s := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    obtain ⟨a, _, rfl⟩ := (hmem2 i).1 hi2
    have := hJ1'.1 _ hi1
    omega
  have hJ : J1 ∪ J2s ∈ windowCollections m (n + k) := by
    show (∀ i ∈ J1 ∪ J2s, i + m ≤ n + k) ∧ ∀ i ∈ J1 ∪ J2s, ∀ j ∈ J1 ∪ J2s, i < j → i + m ≤ j
    refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · rcases Finset.mem_union.1 hi with hi | hi
      · have := hJ1'.1 i hi; omega
      · obtain ⟨a, ha, rfl⟩ := (hmem2 i).1 hi
        have := hJ2'.1 a ha; omega
    · rcases Finset.mem_union.1 hi with hi | hi <;> rcases Finset.mem_union.1 hj with hj | hj
      · exact hJ1'.2 i hi j hj hij
      · obtain ⟨b, _, rfl⟩ := (hmem2 j).1 hj
        have := hJ1'.1 i hi; omega
      · obtain ⟨a, _, rfl⟩ := (hmem2 i).1 hi
        have := hJ1'.1 j hj; omega
      · obtain ⟨a, ha, rfl⟩ := (hmem2 i).1 hi
        obtain ⟨b, hb, rfl⟩ := (hmem2 j).1 hj
        have := hJ2'.2 a ha b hb (by omega); omega
  have hsum : ∑ i ∈ J1 ∪ J2s, windowSurplus m c (fun _ => s) i =
      ∑ i ∈ J1, windowSurplus m c (fun _ => s) i +
        ∑ i ∈ J2, windowSurplus m (fun t => c (t + n)) (fun _ => s) i := by
    rw [Finset.sum_union hdisj, hJ2s, Finset.sum_map]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [windowSurplus, addRightEmbedding_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show i + n + j = i + j + n by ring]
  rw [e1, e2, ← hsum]
  exact le_packing hm c _ hJ

lemma pack_meas {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω] (D : ℕ → Ω → ℝ)
    (hD : ∀ k, Measurable (D k)) (s : ℝ) :
    ∀ n, Measurable (fun ω => packing m n (fun k => D k ω) (fun _ => s)) := by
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

/-! ### FIFO dynamics under a fixed base stock -/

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

lemma leftover_le {v : ℕ → ℝ} (dd : ℝ) (k : ℕ) : leftover v dd k ≤ v k := min_le_left _ _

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

lemma preInv_top (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, m - 1 ≤ k → preInv m d y t k = 0 := by
  intro t
  cases t with
  | zero => intro k _; simp [preInv]
  | succ t =>
    intro k hk
    have : ¬ (k + 1 < m) := by omega
    simp only [preInv, ageStock, if_neg this]

lemma sum_postOrder (m : ℕ) (hm : 1 ≤ m) (x : ℕ → ℝ) (r : ℝ) :
    ∑ j ∈ Finset.range m, postOrder m x r j = max (∑ j ∈ Finset.range m, x j) r := by
  have h1 : ∀ j, postOrder m x r j = x j +
      (if j = m - 1 then max 0 (r - ∑ i ∈ Finset.range m, x i) else 0) := by
    intro j
    by_cases hj : j = m - 1
    · simp only [postOrder, if_pos hj]
    · simp only [postOrder, if_neg hj, add_zero]
  simp only [h1, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' (Finset.range m) (m - 1)]
  rw [if_pos (Finset.mem_range.2 (by omega))]
  set I := ∑ j ∈ Finset.range m, x j
  rcases le_total I r with h | h
  · rw [max_eq_right (by linarith : (0 : ℝ) ≤ r - I), max_eq_right h]
    ring
  · rw [max_eq_left (by linarith : r - I ≤ 0), max_eq_left h, add_zero]

/-- Total stock never exceeds a common upper bound of the targets. -/
lemma total_le (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (s : ℝ) (hs : 0 ≤ s) (hy : ∀ t, y t ≤ s) :
    ∀ t, ∑ j ∈ Finset.range m, preInv m d y t j ≤ s := by
  intro t
  induction t with
  | zero => simp [preInv, hs]
  | succ t ih =>
    set v := postOrder m (preInv m d y t) (y t) with hv
    have hv0 : ∀ k, 0 ≤ v k := postOrder_nonneg (preInv_nonneg m d y t) _
    have hpost : ∑ j ∈ Finset.range m, v j ≤ s := by
      rw [hv, sum_postOrder m hm]
      exact max_le ih (hy t)
    have hvm : v m = 0 := by
      rw [hv]
      simp only [postOrder, if_neg (show m ≠ m - 1 by omega)]
      exact preInv_top m d y t m (by omega)
    have hterm : ∀ j ∈ Finset.range m, preInv m d y (t + 1) j ≤ v (j + 1) := by
      intro j _
      by_cases hj : j + 1 < m
      · simp only [preInv, ageStock, if_pos hj]
        exact leftover_le _ _
      · simp only [preInv, ageStock, if_neg hj]
        exact hv0 _
    have h1 := Finset.sum_range_succ' v m
    have h2 := Finset.sum_range_succ v m
    rw [hvm, add_zero] at h2
    calc ∑ j ∈ Finset.range m, preInv m d y (t + 1) j ≤ ∑ j ∈ Finset.range m, v (j + 1) :=
          Finset.sum_le_sum hterm
      _ ≤ s := by linarith [hv0 0]

lemma stock_const (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (hs : 0 ≤ s) (t : ℕ) :
    stockAfterOrder m d (fun _ => s) t = s := by
  simp only [stockAfterOrder, postInv]
  rw [sum_postOrder m hm]
  exact max_eq_right (total_le m hm d (fun _ => s) s hs (fun _ => le_refl s) t)

lemma expiry_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ expiry m d y t :=
  leftover_nonneg (postOrder_nonneg (preInv_nonneg m d y t) _) _ _

/-! ### Independence and stationarity of the demand sequence -/

lemma demand_meas {μ : Measure ℝ} (S : DemandEnv μ) (k : ℕ) : Measurable (S.D k) :=
  (S.meas k).mono (S.𝓕.le (k + 1)) le_rfl

/-- The demands of an environment are mutually independent. -/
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

/-- The demand sequence from any period on has the i.i.d. law. -/
lemma demand_law_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k : ℕ) :
    S.P.map (fun ω (t : ℕ) => S.D (t + k) ω) = Measure.infinitePi (fun _ : ℕ => μ) := by
  have hind : iIndepFun (fun t => S.D (t + k)) S.P :=
    (demand_iIndep S).precomp (g := fun t => t + k) (fun a b hab => by simpa using hab)
  refine (hind.map_fun_eq_infinitePi_map (fun t => demand_meas S (t + k))).trans ?_
  congr 1
  funext t
  exact S.law (t + k)

lemma integral_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ)
    (F : (ℕ → ℝ) → ℝ) (hF : Measurable F) (k : ℕ) :
    ∫ ω, F (fun t => S.D (t + k) ω) ∂S.P = ∫ ω, F (fun t => S.D t ω) ∂S.P := by
  have hX : ∀ k, Measurable (fun ω (t : ℕ) => S.D (t + k) ω) := fun k =>
    measurable_pi_lambda _ fun t => demand_meas S (t + k)
  have e : ∀ k, ∫ ω, F (fun t => S.D (t + k) ω) ∂S.P =
      ∫ c, F c ∂(Measure.infinitePi fun _ : ℕ => μ) := by
    intro k
    rw [← demand_law_shift S k, integral_map (hX k).aemeasurable hF.aestronglyMeasurable]
  have e0 := e 0
  simp only [add_zero] at e0
  rw [e k, e0]

/-! ### The one-period loss -/

noncomputable def lossAt (h p s x : ℝ) : ℝ := h * max 0 (s - x) + p * max 0 (x - s)

lemma lossAt_nonneg {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (s x : ℝ) : 0 ≤ lossAt h p s x :=
  add_nonneg (mul_nonneg hh (le_max_left _ _)) (mul_nonneg hp (le_max_left _ _))

lemma lossAt_meas (h p s : ℝ) : Measurable (lossAt h p s) := by
  unfold lossAt
  fun_prop

lemma lossAt_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hint : Integrable id μ)
    {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (s : ℝ) : Integrable (lossAt h p s) μ := by
  have hg : Integrable (fun x : ℝ => (h + p) * (|s| + |x|)) μ :=
    ((integrable_const |s|).add hint.abs).const_mul (h + p)
  refine Integrable.mono' hg (lossAt_meas h p s).aestronglyMeasurable (ae_of_all _ (fun x => ?_))
  have h1 : max 0 (s - x) ≤ |s| + |x| :=
    max_le (by positivity) (by linarith [le_abs_self s, neg_le_abs x])
  have h2 : max 0 (x - s) ≤ |s| + |x| :=
    max_le (by positivity) (by linarith [le_abs_self x, neg_le_abs s])
  rw [Real.norm_eq_abs, abs_of_nonneg (lossAt_nonneg hh hp s x)]
  unfold lossAt
  nlinarith [mul_le_mul_of_nonneg_left h1 hh, mul_le_mul_of_nonneg_left h2 hp]

end BaseStockAvgAux

open BaseStockAvgAux in
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w)
    (S : DemandEnv μ) (s : ℝ) (hs : 0 ≤ s) :
    ∃ W : ℝ,
      Tendsto (fun n : ℕ => (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) / n)
        atTop (nhds W) ∧
      avgCost S m h p w (fun _ _ => s) = ENNReal.ofReal (mismatch μ h p s + w * W) := by
  have hDm : ∀ k, Measurable (S.D k) := demand_meas S
  have hDint : ∀ k, Integrable (S.D k) S.P := by
    intro k
    have h1 : Integrable id (S.P.map (S.D k)) := by rw [S.law k]; exact hint
    exact (integrable_map_measure h1.aestronglyMeasurable (hDm k).aemeasurable).1 h1
  have hInt : ∀ n, Integrable (fun ω => packing m n (fun k => S.D k ω) (fun _ => s)) S.P :=
    fun n => pack_integrable hm S.D hDm hDint s n
  set a : ℕ → ℝ := fun n => ∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P with ha
  -- superadditivity of the mean packing value
  have hsup : ∀ n k, a n + a k ≤ a (n + k) := by
    intro n k
    have hIntS : Integrable (fun ω => packing m k (fun t => S.D (t + n) ω) (fun _ => s)) S.P :=
      pack_integrable hm (fun t => S.D (t + n)) (fun t => hDm _) (fun t => hDint _) s k
    have hshift : ∫ ω, packing m k (fun t => S.D (t + n) ω) (fun _ => s) ∂S.P = a k :=
      integral_shift S (fun c => packing m k c (fun _ => s))
        (pack_meas hm (fun j (c : ℕ → ℝ) => c j) (fun j => measurable_pi_apply j) s k) n
    have hmono : ∫ ω, (packing m n (fun t => S.D t ω) (fun _ => s) +
        packing m k (fun t => S.D (t + n) ω) (fun _ => s)) ∂S.P ≤ a (n + k) :=
      integral_mono ((hInt n).add hIntS) (hInt (n + k))
        (fun ω => packing_superadd hm (fun t => S.D t ω) s n k)
    rw [integral_add (hInt n) hIntS, hshift] at hmono
    exact hmono
  -- linear upper bound
  set M : ℝ := ∫ x, |x| ∂μ with hM
  have hM0 : 0 ≤ M := integral_nonneg fun x => abs_nonneg x
  have habs : ∀ k, ∫ ω, |S.D k ω| ∂S.P = M := by
    intro k
    calc ∫ ω, |S.D k ω| ∂S.P = ∫ x, |x| ∂(S.P.map (S.D k)) :=
          (integral_map (hDm k).aemeasurable continuous_abs.aestronglyMeasurable).symm
      _ = M := by rw [S.law k]
  have hbound : ∀ n, a n ≤ n * (|s| + m * M) := by
    intro n
    have hgi : ∀ i, Integrable (fun ω => |s| + ∑ j ∈ Finset.range m, |S.D (i + j) ω|) S.P :=
      fun i => (integrable_const _).add (integrable_finsetSum _ fun j _ => (hDint _).abs)
    have hg : Integrable (fun ω => ∑ i ∈ Finset.range n,
        (|s| + ∑ j ∈ Finset.range m, |S.D (i + j) ω|)) S.P :=
      integrable_finsetSum _ fun i _ => hgi i
    have hle : a n ≤ ∫ ω, ∑ i ∈ Finset.range n,
        (|s| + ∑ j ∈ Finset.range m, |S.D (i + j) ω|) ∂S.P := by
      refine integral_mono (hInt n) hg fun ω => ?_
      refine (pack_upper hm _ s n).trans (Finset.sum_le_sum fun i _ => ?_)
      apply max_le (by positivity)
      simp only [windowSurplus]
      have h1 := Finset.abs_sum_le_sum_abs (fun j => S.D (i + j) ω) (Finset.range m)
      linarith [le_abs_self s, neg_le_abs (∑ j ∈ Finset.range m, S.D (i + j) ω)]
    have heq : ∀ i, ∫ ω, (|s| + ∑ j ∈ Finset.range m, |S.D (i + j) ω|) ∂S.P = |s| + m * M := by
      intro i
      rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => (hDint _).abs),
        integral_finsetSum _ fun j _ => (hDint _).abs]
      simp only [habs, integral_const, Finset.sum_const, Finset.card_range, probReal_univ,
        smul_eq_mul, one_mul, nsmul_eq_mul]
    rw [integral_finsetSum _ fun i _ => hgi i] at hle
    simp only [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    exact hle
  -- Fekete's lemma
  have hsub : Subadditive (fun n => -a n) := fun n k => by
    have := hsup n k
    show -a (n + k) ≤ -a n + -a k
    linarith
  have hbdd : BddBelow (Set.range fun n : ℕ => (-a n) / n) := by
    refine ⟨-(|s| + m * M), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hC : 0 ≤ |s| + m * M := add_nonneg (abs_nonneg s) (mul_nonneg (Nat.cast_nonneg m) hM0)
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Nat.cast_zero, div_zero]
      linarith
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      show -(|s| + m * M) ≤ -a n / n
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ hn']
      linarith [hbound n]
  have hW : Tendsto (fun n : ℕ => a n / n) atTop (nhds (-hsub.lim)) := by
    refine (hsub.tendsto_lim hbdd).neg.congr fun n => ?_
    simp only [neg_div, neg_neg]
  refine ⟨-hsub.lim, hW, ?_⟩
  -- the cost of each block
  have hae : ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
    rw [ae_all_iff]
    intro t
    rw [ae_iff]
    have e : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
      ext ω
      simp
    rw [e, ← Measure.map_apply (hDm t) measurableSet_Iio, S.law t, hμ]
  have hLD : ∀ t, Integrable (fun ω => lossAt h p s (S.D t ω)) S.P := by
    intro t
    have h1 : Integrable (lossAt h p s) (S.P.map (S.D t)) := by
      rw [S.law t]; exact lossAt_integrable μ hint hh.le hp.le s
    exact h1.comp_measurable (hDm t)
  have hLE : ∀ t, ∫ ω, lossAt h p s (S.D t ω) ∂S.P = mismatch μ h p s := by
    intro t
    calc ∫ ω, lossAt h p s (S.D t ω) ∂S.P = ∫ x, lossAt h p s x ∂(S.P.map (S.D t)) :=
          (integral_map (hDm t).aemeasurable (lossAt_meas h p s).aestronglyMeasurable).symm
      _ = ∫ x, lossAt h p s x ∂μ := by rw [S.law t]
      _ = mismatch μ h p s := rfl
  have hcost : ∀ n : ℕ, ∫⁻ ω, ∑ t ∈ Finset.range n,
      ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun _ => s) t) ∂S.P =
      ENNReal.ofReal (n * mismatch μ h p s + w * a n) := by
    intro n
    have hnn : ∀ ω t, 0 ≤ periodCost m h p w (fun k => S.D k ω) (fun _ => s) t := by
      intro ω t
      simp only [periodCost]
      have := expiry_nonneg m (fun k => S.D k ω) (fun _ => s) t
      have h1 : 0 ≤ h * max 0 (stockAfterOrder m (fun k => S.D k ω) (fun _ => s) t - S.D t ω) :=
        mul_nonneg hh.le (le_max_left _ _)
      have h2 : 0 ≤ p * max 0 (S.D t ω - stockAfterOrder m (fun k => S.D k ω) (fun _ => s) t) :=
        mul_nonneg hp.le (le_max_left _ _)
      nlinarith [mul_nonneg hw this]
    have hpath : ∀ᵐ ω ∂S.P, ∑ t ∈ Finset.range n,
        ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun _ => s) t) =
        ENNReal.ofReal (∑ t ∈ Finset.range n, lossAt h p s (S.D t ω) +
          w * packing m n (fun k => S.D k ω) (fun _ => s)) := by
      filter_upwards [hae] with ω hω
      rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => hnn ω t]
      congr 1
      have hfifo := fifo_expiry_eq_packing m hm (fun k => S.D k ω) (fun _ => s) hω
        (fun _ => hs) n
      have hper : ∀ t, periodCost m h p w (fun k => S.D k ω) (fun _ => s) t =
          lossAt h p s (S.D t ω) + w * expiry m (fun k => S.D k ω) (fun _ => s) t := by
        intro t
        simp only [periodCost, lossAt, stock_const m hm (fun k => S.D k ω) s hs t]
      simp only [hper]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hfifo]
    have hint2 : Integrable (fun ω => ∑ t ∈ Finset.range n, lossAt h p s (S.D t ω) +
        w * packing m n (fun k => S.D k ω) (fun _ => s)) S.P :=
      (integrable_finsetSum _ fun t _ => hLD t).add ((hInt n).const_mul w)
    have hnn2 : 0 ≤ᵐ[S.P] fun ω => ∑ t ∈ Finset.range n, lossAt h p s (S.D t ω) +
        w * packing m n (fun k => S.D k ω) (fun _ => s) :=
      ae_of_all _ fun ω => add_nonneg (Finset.sum_nonneg fun t _ => lossAt_nonneg hh.le hp.le _ _)
        (mul_nonneg hw (pack_nonneg hm _ s n))
    rw [lintegral_congr_ae hpath, ← ofReal_integral_eq_lintegral_ofReal hint2 hnn2]
    congr 1
    rw [integral_add (integrable_finsetSum _ fun t _ => hLD t) ((hInt n).const_mul w),
      integral_finsetSum _ fun t _ => hLD t, integral_const_mul]
    simp only [hLE, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ha]
  -- the limit of the averages
  have hconv : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∫⁻ ω, ∑ t ∈ Finset.range n,
      ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun _ => s) t) ∂S.P) atTop
      (nhds (ENNReal.ofReal (mismatch μ h p s + w * -hsub.lim))) := by
    have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (mismatch μ h p s + w * (a n / n))) atTop
        (nhds (ENNReal.ofReal (mismatch μ h p s + w * -hsub.lim))) :=
      ENNReal.tendsto_ofReal ((hW.const_mul w).const_add _)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hcost n]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : mismatch μ h p s + w * (a n / n) = (n * mismatch μ h p s + w * a n) / n := by
      field_simp
    rw [e, ENNReal.ofReal_div_of_pos hn', ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]
  exact hconv.limsup_eq
