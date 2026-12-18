-- Prove2me | solution 1 for MoriSovereignty.lyapunov_nonatomic_subset
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:42:25.58695+00:00
-- url     : https://prove2.me/submissions/f353b889-e5d7-47af-bed7-ca023fd9f056

import Mathlib
import Definitions.hex_67.hex_11.Def_MoriSovereignty_Savage
import Theorems.hex_07.hex_43.Thm_MoriSovereignty_sierpinski_nonatomic_intermediate_value

namespace MoriSovereignty.Lyap

/-- **LP rounding (Carathéodory).** Weights in `[0,1]` on a finite family of vectors in `ℝ^κ` can
be moved, keeping the weighted sum and every weight that is already `0` or `1`, so that at most
`card κ` weights remain strictly between `0` and `1`. -/
theorem round {ι κ : Type*} [Fintype κ] (s : Finset ι) (v : ι → κ → ℝ) :
    ∀ (N : ℕ) (w : ι → ℝ), (s.filter (fun i => 0 < w i ∧ w i < 1)).card = N →
      (∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) →
      ∃ w' : ι → ℝ, (∀ i ∈ s, 0 ≤ w' i ∧ w' i ≤ 1) ∧
        (∀ k, ∑ i ∈ s, w' i * v i k = ∑ i ∈ s, w i * v i k) ∧
        (∀ i ∈ s, (w i = 0 ∨ w i = 1) → w' i = w i) ∧
        (s.filter (fun i => 0 < w' i ∧ w' i < 1)).card ≤ Fintype.card κ := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro w hN hw
  by_cases hsmall : N ≤ Fintype.card κ
  · exact ⟨w, hw, fun _ => rfl, fun _ _ _ => rfl, hN ▸ hsmall⟩
  push Not at hsmall
  set T := s.filter (fun i => 0 < w i ∧ w i < 1) with hT
  -- the fractional vectors are linearly dependent
  have hdep : ¬ LinearIndepOn ℝ v (T : Set ι) := by
    intro hli
    have h1 := LinearIndependent.fintype_card_le_finrank hli
    simp only [Module.finrank_fintype_fun_eq_card, Finset.coe_sort_coe, Fintype.card_coe] at h1
    omega
  obtain ⟨g, hg, i1, hi1T, hi1⟩ := not_linearIndepOn_finset_iff.1 hdep
  let G : ι → ℝ := fun i => if i ∈ T then g i else 0
  have hGsum : ∀ k, ∑ i ∈ s, G i * v i k = 0 := by
    intro k
    have hTs : T ⊆ s := Finset.filter_subset _ _
    have : ∑ i ∈ s, G i * v i k = ∑ i ∈ T, g i * v i k := by
      rw [← Finset.sum_subset hTs]
      · exact Finset.sum_congr rfl fun i hi => by simp [G, hi]
      · intro i _ hi; simp [G, hi]
    rw [this]
    have := congrFun hg k
    simpa [Finset.sum_apply, smul_eq_mul] using this
  -- the step length
  let S' := T.filter (fun i => g i ≠ 0)
  have hS' : S'.Nonempty := ⟨i1, Finset.mem_filter.2 ⟨hi1T, hi1⟩⟩
  let b : ι → ℝ := fun i => if 0 < g i then (1 - w i) / g i else w i / (-g i)
  let lam := S'.inf' hS' b
  have hbpos : ∀ i ∈ S', 0 < b i := by
    intro i hi
    obtain ⟨hiT, hgi⟩ := Finset.mem_filter.1 hi
    obtain ⟨-, hw0, hw1⟩ := Finset.mem_filter.1 hiT
    simp only [b]
    split_ifs with h
    · exact div_pos (by linarith) h
    · exact div_pos hw0 (by push Not at h; exact neg_pos.2 (lt_of_le_of_ne h hgi))
  have hlam : 0 < lam := (Finset.lt_inf'_iff hS').2 hbpos
  have hlamle : ∀ i ∈ S', lam ≤ b i := fun i hi => Finset.inf'_le _ hi
  obtain ⟨i0, hi0, hi0eq⟩ := Finset.exists_mem_eq_inf' hS' b
  let w1 : ι → ℝ := fun i => w i + lam * G i
  have hw1 : ∀ i ∈ s, 0 ≤ w1 i ∧ w1 i ≤ 1 := by
    intro i hi
    by_cases hiT : i ∈ T
    · by_cases hgi : g i = 0
      · simp [w1, G, hiT, hgi, hw i hi]
      · have hiS : i ∈ S' := Finset.mem_filter.2 ⟨hiT, hgi⟩
        have hl := hlamle i hiS
        obtain ⟨-, hw0, hw1'⟩ := Finset.mem_filter.1 hiT
        simp only [w1, G, hiT, if_true]
        simp only [b] at hl
        split_ifs at hl with h
        · rw [le_div_iff₀ h] at hl
          constructor <;> nlinarith
        · have hneg : 0 < -g i := neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hgi)
          rw [le_div_iff₀ hneg] at hl
          constructor <;> nlinarith
    · simp [w1, G, hiT, hw i hi]
  have hfrac : s.filter (fun i => 0 < w1 i ∧ w1 i < 1) ⊆ T.erase i0 := by
    intro i hi
    obtain ⟨his, h0, h1⟩ := Finset.mem_filter.1 hi
    have hiT : i ∈ T := by
      by_contra hiT
      have : w1 i = w i := by simp [w1, G, hiT]
      rw [this] at h0 h1
      exact hiT (Finset.mem_filter.2 ⟨his, h0, h1⟩)
    refine Finset.mem_erase.2 ⟨?_, hiT⟩
    rintro rfl
    obtain ⟨hiT0, hgi0⟩ := Finset.mem_filter.1 hi0
    have hv : w1 i = w i + b i * g i := by
      have hl : lam = b i := hi0eq
      show w i + lam * G i = _
      rw [hl]; simp [G, hiT0]
    rw [hv] at h0 h1
    by_cases h : 0 < g i
    · have : b i * g i = 1 - w i := by
        simp only [b, if_pos h]; field_simp
      linarith
    · have : b i * g i = - w i := by
        simp only [b, if_neg h]; field_simp
      linarith
  have hcard : (s.filter (fun i => 0 < w1 i ∧ w1 i < 1)).card < N := by
    have := Finset.card_le_card hfrac
    rw [Finset.card_erase_of_mem (Finset.mem_filter.1 hi0).1] at this
    have hpos : 0 < T.card := Finset.card_pos.2 ⟨i1, hi1T⟩
    omega
  obtain ⟨w', hw'1, hw'2, hw'3, hw'4⟩ := ih _ hcard w1 rfl hw1
  refine ⟨w', hw'1, fun k => ?_, fun i hi h01 => ?_, hw'4⟩
  · rw [hw'2 k]
    simp only [w1, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hGsum k,
      mul_zero, add_zero]
  · have hiT : i ∉ T := by
      intro hiT
      obtain ⟨-, h0, h1⟩ := Finset.mem_filter.1 hiT
      rcases h01 with h | h <;> linarith
    have e : w1 i = w i := by simp [w1, G, hiT]
    rw [hw'3 i hi (e ▸ h01), e]

end MoriSovereignty.Lyap

open MeasureTheory MoriSovereignty

namespace MoriSovereignty.Lyap

theorem sum_range_two_mul (N : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.range (2 * N), f m = ∑ m ∈ Finset.range N, (f (2 * m) + f (2 * m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem nonatomic_sum {S κ : Type*} [MeasurableSpace S] [Fintype κ] (μ : κ → Measure S)
    [∀ k, IsFiniteMeasure (μ k)] (hμ : ∀ k, IsNonatomic (μ k)) : IsNonatomic (∑ k, μ k) := by
  classical
  intro A hA hpos
  rw [Measure.finsetSum_apply] at hpos
  obtain ⟨k, -, hk⟩ := Finset.sum_pos_iff.1 hpos
  obtain ⟨B, hBA, hB, hB0, hBlt⟩ := hμ k A hA hk
  refine ⟨B, hBA, hB, ?_, ?_⟩
  · rw [Measure.finsetSum_apply]
    exact lt_of_lt_of_le hB0 (Finset.single_le_sum (f := fun j => μ j B) (fun j _ => zero_le)
      (Finset.mem_univ k))
  · have hdiff : 0 < μ k (A \ B) := by
      rw [measure_diff hBA hB.nullMeasurableSet (measure_ne_top _ _)]
      exact tsub_pos_of_lt hBlt
    have hdiff' : 0 < (∑ j, μ j) (A \ B) := by
      rw [Measure.finsetSum_apply]
      exact lt_of_lt_of_le hdiff (Finset.single_le_sum (f := fun j => μ j (A \ B))
        (fun j _ => zero_le) (Finset.mem_univ k))
    have e : (∑ j, μ j) A = (∑ j, μ j) B + (∑ j, μ j) (A \ B) := by
      rw [measure_add_diff hB.nullMeasurableSet, Set.union_eq_right.2 hBA]
    rw [e]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hdiff'.ne'

theorem lyap {S : Type*} [MeasurableSpace S] {κ : Type*} [Fintype κ]
    (μ : κ → Measure S) [∀ k, IsFiniteMeasure (μ k)] (hμ : ∀ k, IsNonatomic (μ k))
    (A : Set S) (hA : MeasurableSet A) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ B ⊆ A, MeasurableSet B ∧ ∀ k, (μ k).real B = t * (μ k).real A := by
  classical
  set ν : Measure S := ∑ k, μ k with hν
  have hνna : IsNonatomic ν := nonatomic_sum μ hμ
  have hνreal : ∀ C, ν.real C = ∑ k, (μ k).real C := by
    intro C
    rw [measureReal_def, hν, Measure.finsetSum_apply,
      ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)]
    rfl
  have hle : ∀ k C, (μ k).real C ≤ ν.real C := by
    intro k C; rw [hνreal]
    exact Finset.single_le_sum (f := fun j => (μ j).real C) (fun j _ => measureReal_nonneg)
      (Finset.mem_univ k)
  -- halving with respect to `ν`
  have hhalf : ∀ C : Set S, ∃ D : Set S, MeasurableSet C →
      D ⊆ C ∧ MeasurableSet D ∧ ν.real D = ν.real C / 2 := by
    intro C
    by_cases hC : MeasurableSet C
    · have h0 : 0 ≤ ν.real C := measureReal_nonneg
      obtain ⟨D, h1, h2, h3⟩ := sierpinski_nonatomic_intermediate_value ν hνna C hC
        (ν.real C / 2) (by positivity) (by linarith)
      exact ⟨D, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h => (hC h).elim⟩
  choose H hH using hhalf
  -- the dyadic cells
  let cell : ℕ → ℕ → Set S := fun K => Nat.rec (motive := fun _ => ℕ → Set S) (fun m => if m = 0 then A else ∅)
    (fun _ c m => if m % 2 = 0 then H (c (m / 2)) else c (m / 2) \ H (c (m / 2))) K
  have hc0 : ∀ m, cell 0 m = if m = 0 then A else ∅ := fun m => rfl
  have hcs : ∀ K m, cell (K + 1) m = if m % 2 = 0 then H (cell K (m / 2))
      else cell K (m / 2) \ H (cell K (m / 2)) := fun K m => rfl
  have hcm : ∀ K m, MeasurableSet (cell K m) ∧ cell K m ⊆ A := by
    intro K; induction K with
    | zero => intro m; rw [hc0]; split_ifs <;> simp [hA]
    | succ K ih =>
      intro m
      obtain ⟨h1, h2, -⟩ := hH _ (ih (m / 2)).1
      rw [hcs]; split_ifs
      · exact ⟨h2, h1.trans (ih _).2⟩
      · exact ⟨(ih _).1.diff h2, Set.diff_subset.trans (ih _).2⟩
  have hνA : 0 ≤ ν.real A := measureReal_nonneg
  have hcν : ∀ K m, ν.real (cell K m) ≤ ν.real A / 2 ^ K := by
    intro K; induction K with
    | zero => intro m; rw [hc0]; split_ifs <;> simp [hνA]
    | succ K ih =>
      intro m
      obtain ⟨h1, h2, h3⟩ := hH _ (hcm K (m / 2)).1
      have := ih (m / 2)
      rw [hcs, pow_succ, ← div_div]; split_ifs
      · rw [h3]; linarith
      · rw [measureReal_diff h1 h2, h3]; linarith
  have hsub : ∀ K n, cell (K + 1) n ⊆ cell K (n / 2) := by
    intro K n; rw [hcs]; split_ifs
    · exact (hH _ (hcm K (n / 2)).1).1
    · exact Set.diff_subset
  have hdisj : ∀ K m m', m ≠ m' → Disjoint (cell K m) (cell K m') := by
    intro K; induction K with
    | zero => intro m m' h; rw [hc0, hc0]; split_ifs <;> simp_all
    | succ K ih =>
      intro m m' h
      by_cases hp : m / 2 = m' / 2
      · rw [hcs, hcs, ← hp]
        split_ifs with ha hb hb
        · omega
        · exact Set.disjoint_sdiff_right
        · exact Set.disjoint_sdiff_left
        · omega
      · exact (ih _ _ hp).mono (hsub K m) (hsub K m')
  have hsplit : ∀ k K m, (μ k).real (cell (K + 1) (2 * m)) + (μ k).real (cell (K + 1) (2 * m + 1))
      = (μ k).real (cell K m) := by
    intro k K m
    obtain ⟨h1, h2, -⟩ := hH _ (hcm K m).1
    rw [hcs, hcs]
    have e1 : 2 * m / 2 = m := by omega
    have e2 : (2 * m + 1) / 2 = m := by omega
    have e3 : (2 * m) % 2 = 0 := by omega
    have e4 : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [if_pos e3, if_neg e4, e1, e2, measureReal_diff h1 h2]
    ring
  have hcover : ∀ K m, cell K m ⊆ cell (K + 1) (2 * m) ∪ cell (K + 1) (2 * m + 1) := by
    intro K m x hx
    rw [hcs, hcs]
    have e1 : 2 * m / 2 = m := by omega
    have e2 : (2 * m + 1) / 2 = m := by omega
    have e3 : (2 * m) % 2 = 0 := by omega
    have e4 : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [if_pos e3, if_neg e4, e1, e2]
    by_cases hxH : x ∈ H (cell K m)
    · exact Or.inl hxH
    · exact Or.inr ⟨hx, hxH⟩
  -- the weights
  have hround : ∀ (s : Finset ℕ) (v : ℕ → κ → ℝ) (u : ℕ → ℝ), ∃ u' : ℕ → ℝ,
      (∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) → (∀ i ∈ s, 0 ≤ u' i ∧ u' i ≤ 1) ∧
        (∀ k, ∑ i ∈ s, u' i * v i k = ∑ i ∈ s, u i * v i k) ∧
        (∀ i ∈ s, (u i = 0 ∨ u i = 1) → u' i = u i) ∧
        (s.filter (fun i => 0 < u' i ∧ u' i < 1)).card ≤ Fintype.card κ := by
    intro s v u
    by_cases h : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1
    · obtain ⟨u', h'⟩ := round s v _ u rfl h
      exact ⟨u', fun _ => h'⟩
    · exact ⟨u, fun h' => (h h').elim⟩
  choose R hR using hround
  let vv : ℕ → ℕ → κ → ℝ := fun K m k => (μ k).real (cell K m)
  let w : ℕ → ℕ → ℝ := fun K => Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => t)
    (fun K wK => R (Finset.range (2 ^ (K + 1))) (vv (K + 1)) (fun m => wK (m / 2))) K
  have hw0 : w 0 = fun _ => t := rfl
  have hws : ∀ K, w (K + 1) = R (Finset.range (2 ^ (K + 1))) (vv (K + 1))
      (fun m => w K (m / 2)) := fun K => rfl
  clear_value w
  have hrange : ∀ K m, m ∈ Finset.range (2 ^ (K + 1)) → m / 2 ∈ Finset.range (2 ^ K) := by
    intro K m hm
    simp only [Finset.mem_range] at hm ⊢
    rw [pow_succ] at hm
    omega
  have inv : ∀ K, (∀ m ∈ Finset.range (2 ^ K), 0 ≤ w K m ∧ w K m ≤ 1) ∧
      ∀ k, ∑ m ∈ Finset.range (2 ^ K), w K m * (μ k).real (cell K m) = t * (μ k).real A := by
    intro K; induction K with
    | zero =>
      refine ⟨fun m _ => ⟨by rw [hw0]; exact ht0, by rw [hw0]; exact ht1⟩, fun k => ?_⟩
      simp [hw0, hc0]
    | succ K ih =>
      have hb : ∀ m ∈ Finset.range (2 ^ (K + 1)), 0 ≤ w K (m / 2) ∧ w K (m / 2) ≤ 1 :=
        fun m hm => ih.1 _ (hrange K m hm)
      obtain ⟨h1, h2, -, -⟩ := hR (Finset.range (2 ^ (K + 1))) (vv (K + 1))
        (fun m => w K (m / 2)) hb
      refine ⟨by rw [hws]; exact h1, fun k => ?_⟩
      rw [hws, h2 k, pow_succ, mul_comm (2 ^ K) 2, sum_range_two_mul, ← ih.2 k]
      refine Finset.sum_congr rfl fun m _ => ?_
      have e1 : 2 * m / 2 = m := by omega
      have e2 : (2 * m + 1) / 2 = m := by omega
      simp only [vv, e1, e2]
      rw [← hsplit k K m]
      ring
  have hcard : ∀ K, ((Finset.range (2 ^ (K + 1))).filter
      (fun m => 0 < w (K + 1) m ∧ w (K + 1) m < 1)).card ≤ Fintype.card κ := by
    intro K
    have hb : ∀ m ∈ Finset.range (2 ^ (K + 1)), 0 ≤ w K (m / 2) ∧ w K (m / 2) ≤ 1 :=
      fun m hm => (inv K).1 _ (hrange K m hm)
    rw [hws]
    exact (hR _ _ _ hb).2.2.2
  have hone : ∀ K m, m ∈ Finset.range (2 ^ K) → w K m = 1 →
      w (K + 1) (2 * m) = 1 ∧ w (K + 1) (2 * m + 1) = 1 := by
    intro K m hm h1
    have hb : ∀ m ∈ Finset.range (2 ^ (K + 1)), 0 ≤ w K (m / 2) ∧ w K (m / 2) ≤ 1 :=
      fun m hm => (inv K).1 _ (hrange K m hm)
    obtain ⟨-, -, h3, -⟩ := hR (Finset.range (2 ^ (K + 1))) (vv (K + 1))
      (fun m => w K (m / 2)) hb
    have e1 : 2 * m / 2 = m := by omega
    have e2 : (2 * m + 1) / 2 = m := by omega
    have hm' : m < 2 ^ K := Finset.mem_range.1 hm
    have r1 : 2 * m ∈ Finset.range (2 ^ (K + 1)) := by
      rw [Finset.mem_range, pow_succ]; omega
    have r2 : 2 * m + 1 ∈ Finset.range (2 ^ (K + 1)) := by
      rw [Finset.mem_range, pow_succ]; omega
    rw [hws]
    constructor
    · rw [h3 _ r1 (by simp only [e1]; exact Or.inr h1)]; simp only [e1]; exact h1
    · rw [h3 _ r2 (by simp only [e2]; exact Or.inr h1)]; simp only [e2]; exact h1
  -- committed sets
  let Bk : ℕ → Set S := fun K : ℕ =>
    ⋃ (m : ℕ) (_ : m < 2 ^ K ∧ w K m = 1), cell K m
  have hBkeq : ∀ K, Bk K = ⋃ m ∈ (Finset.range (2 ^ K)).filter (fun j => w K j = 1), cell K m := by
    intro K; ext x; simp [Bk]
  have hBkm : ∀ K, MeasurableSet (Bk K) := fun K => by
    rw [hBkeq]; exact Finset.measurableSet_biUnion _ fun m _ => (hcm K m).1
  have hBkA : ∀ K, Bk K ⊆ A := fun K => Set.iUnion₂_subset fun m _ => (hcm K m).2
  have hBmono : Monotone Bk := by
    refine monotone_nat_of_le_succ fun K x hx => ?_
    simp only [Bk, Set.mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨m, ⟨hm', h1⟩, hxm⟩ := hx
    obtain ⟨o1, o2⟩ := hone K m (Finset.mem_range.2 hm') h1
    rcases hcover K m hxm with hx' | hx'
    · exact ⟨2 * m, ⟨by rw [pow_succ]; omega, o1⟩, hx'⟩
    · exact ⟨2 * m + 1, ⟨by rw [pow_succ]; omega, o2⟩, hx'⟩
  have hBkμ : ∀ k K, (μ k).real (Bk K) =
      ∑ m ∈ (Finset.range (2 ^ K)).filter (fun m => w K m = 1), (μ k).real (cell K m) := by
    intro k K
    rw [hBkeq]
    exact measureReal_biUnion_finset (fun m _ m' _ h => hdisj K m m' h)
      (fun m _ => (hcm K m).1)
  -- error estimates
  have hdecomp : ∀ k K, t * (μ k).real A = (μ k).real (Bk K) +
      ∑ m ∈ (Finset.range (2 ^ K)).filter (fun m => ¬ w K m = 1), w K m * (μ k).real (cell K m) := by
    intro k K
    rw [← (inv K).2 k, hBkμ, ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ K)) (fun m => w K m = 1)]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.1 hm).2, one_mul]
  have hlow : ∀ k K, (μ k).real (Bk K) ≤ t * (μ k).real A := by
    intro k K
    rw [hdecomp k K]
    have : 0 ≤ ∑ m ∈ (Finset.range (2 ^ K)).filter (fun m => ¬ w K m = 1),
        w K m * (μ k).real (cell K m) :=
      Finset.sum_nonneg fun m hm =>
        mul_nonneg ((inv K).1 m (Finset.mem_filter.1 hm).1).1 measureReal_nonneg
    linarith
  have hup : ∀ k K, t * (μ k).real A - (μ k).real (Bk (K + 1)) ≤
      Fintype.card κ * (ν.real A / 2 ^ (K + 1)) := by
    intro k K
    rw [hdecomp k (K + 1), add_sub_cancel_left]
    set c := ν.real A / 2 ^ (K + 1)
    have hc : 0 ≤ c := by positivity
    calc ∑ m ∈ (Finset.range (2 ^ (K + 1))).filter (fun m => ¬ w (K + 1) m = 1),
          w (K + 1) m * (μ k).real (cell (K + 1) m)
        ≤ ∑ m ∈ (Finset.range (2 ^ (K + 1))).filter (fun m => ¬ w (K + 1) m = 1),
          (if 0 < w (K + 1) m ∧ w (K + 1) m < 1 then c else 0) := by
          refine Finset.sum_le_sum fun m hm => ?_
          obtain ⟨hmr, hm1⟩ := Finset.mem_filter.1 hm
          obtain ⟨hw0', hw1'⟩ := (inv (K + 1)).1 m hmr
          split_ifs with hf
          · calc w (K + 1) m * (μ k).real (cell (K + 1) m) ≤ 1 * (μ k).real (cell (K + 1) m) :=
                  mul_le_mul_of_nonneg_right hw1' measureReal_nonneg
              _ ≤ c := by rw [one_mul]; exact (hle k _).trans (hcν (K + 1) m)
          · have : w (K + 1) m = 0 := by
              by_contra h0
              exact hf ⟨lt_of_le_of_ne hw0' (Ne.symm h0), lt_of_le_of_ne hw1' hm1⟩
            rw [this, zero_mul]
      _ ≤ ∑ m ∈ Finset.range (2 ^ (K + 1)),
          (if 0 < w (K + 1) m ∧ w (K + 1) m < 1 then c else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun m _ _ => by split_ifs <;> linarith)
      _ = ((Finset.range (2 ^ (K + 1))).filter
            (fun m => 0 < w (K + 1) m ∧ w (K + 1) m < 1)).card * c := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Fintype.card κ * c :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard K) hc
  -- the limit
  refine ⟨⋃ K, Bk K, Set.iUnion_subset hBkA, MeasurableSet.iUnion hBkm, fun k => ?_⟩
  have hlim : Filter.Tendsto (fun K => (μ k).real (Bk K)) Filter.atTop
      (nhds ((μ k).real (⋃ K, Bk K))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hBmono)
  apply le_antisymm (le_of_tendsto' hlim fun K => hlow k K)
  have htend : Filter.Tendsto (fun K : ℕ => Fintype.card κ * ν.real A * (1 / 2 : ℝ) ^ K)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (Fintype.card κ * ν.real A)
  have hbound : ∀ K : ℕ, t * (μ k).real A - (μ k).real (⋃ K, Bk K) ≤
      Fintype.card κ * ν.real A * (1 / 2 : ℝ) ^ K := by
    intro K
    have h1 := hup k K
    have h2 : (μ k).real (Bk (K + 1)) ≤ (μ k).real (⋃ K, Bk K) :=
      measureReal_mono (Set.subset_iUnion Bk (K + 1))
    have h3 : (Fintype.card κ : ℝ) * (ν.real A / 2 ^ (K + 1)) ≤
        Fintype.card κ * ν.real A * (1 / 2 : ℝ) ^ K := by
      have hx : (0 : ℝ) ≤ Fintype.card κ * ν.real A * (1 / 2 : ℝ) ^ K := by positivity
      have e : (Fintype.card κ : ℝ) * (ν.real A / 2 ^ (K + 1)) =
          (Fintype.card κ * ν.real A * (1 / 2 : ℝ) ^ K) / 2 := by
        rw [pow_succ, one_div, inv_pow]; field_simp
      rw [e]; linarith
    linarith
  have := ge_of_tendsto' htend hbound
  linarith

end MoriSovereignty.Lyap

theorem solution {S : Type*} [MeasurableSpace S] {κ : Type*} [Fintype κ]
    (μ : κ → Measure S) [∀ k, IsFiniteMeasure (μ k)] (hμ : ∀ k, IsNonatomic (μ k))
    (A : Set S) (hA : MeasurableSet A) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ B ⊆ A, MeasurableSet B ∧ ∀ k, (μ k).real B = t * (μ k).real A :=
  MoriSovereignty.Lyap.lyap μ hμ A hA t ht0 ht1
