-- Prove2me | solution 1 for PerishableInventory.marks_procedure_excess
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:53:03.706723+00:00
-- url     : https://prove2.me/submissions/c07a0599-2f0f-4e99-b7ac-1a071690ba34

import Mathlib
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks
import Theorems.hex_db.hex_41.Thm_PerishableInventory_base_stock_average_cost
import Theorems.hex_86.hex_36.Thm_PerishableInventory_expiry_rate_shape
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! Proof of `marks_procedure_excess` (Proposition 2, the calibration error). Below a clearing
demand the reversed store of a block agrees with the reversed store of its clearing cycle, so
the block marks are the cycle marks except on blocks without a clearing demand, whose expected
number is bounded. With convexity of `P_n` this gives `C(y) - C(s) ≤ c(y) (y - s)` on `[0, z]`,
where `c(y)` is the mean slope estimate on a fresh i.i.d. sequence. The draws after the current
position are independent of the past and have the law `μ^ℕ`, so each step has conditional mean
`c(s_j)`. Induction on the number of iterations, splitting on the length of the first cycle,
gives the projected subgradient bound; Jensen and a lower bound on `C_1` finish the proof.
Helpers copied from verified proofs carry the prefix `mpe_`. -/

/-! ## Recursion and marks (copied from the verified `reversed_store_joint_charge` proof) -/

/-- Packing over the periods `a, ..., a + n - 1` at the constant target `σ`. -/
noncomputable def mpeQ (m : ℕ) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) : ℝ :=
  packing m n (fun i => d (a + i)) (fun _ => σ)

/-- Surplus of the window that starts at `a`. -/
noncomputable def mpeW (m : ℕ) (d : ℕ → ℝ) (σ : ℝ) (a : ℕ) : ℝ :=
  σ - ∑ j ∈ Finset.range m, d (a + j)

theorem mpe_Q_zero (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) (hn : n < m) :
    mpeQ m d σ a n = 0 :=
  (packing_recursion m hm _).1 _ n hn

theorem mpe_Q_last (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) (hn : m ≤ n) :
    mpeQ m d σ a n =
      max (mpeQ m d σ a (n - 1)) (mpeQ m d σ a (n - m) + mpeW m d σ (a + (n - m))) := by
  unfold mpeQ
  rw [(packing_recursion m hm _).2.1 _ n hn]
  congr 2
  unfold windowSurplus mpeW
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [add_assoc]

theorem mpe_max_id (A B C D x y : ℝ) :
    max (max A (B + x)) (max C (D + x) + y) = max (max A (C + y)) (max B (D + y) + x) := by
  have h1 : max C (D + x) + y = max (C + y) (D + y + x) := by
    rw [← max_add_add_right, add_right_comm]
  have h2 : max B (D + y) + x = max (B + x) (D + y + x) := by
    rw [← max_add_add_right]
  rw [h1, h2, max_max_max_comm]

/-- First-window recursion: either the first window is skipped or it is taken. -/
theorem mpe_Q_first (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) :
    ∀ n a, m ≤ n → mpeQ m d σ a n =
      max (mpeQ m d σ (a + 1) (n - 1)) (mpeQ m d σ (a + m) (n - m) + mpeW m d σ a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hn
  have hz := mpe_Q_zero m hm d σ
  have hl := mpe_Q_last m hm d σ
  rw [hl a n hn]
  rcases Nat.lt_or_ge (n - 1) m with h1 | h1
  · have e : n - m = 0 := by omega
    rw [e, hz a (n - 1) h1, hz a 0 (by omega), hz (a + 1) (n - 1) h1, hz (a + m) 0 (by omega),
      add_zero]
  · rcases Nat.lt_or_ge (n - m) m with h2 | h2
    · rw [ih (n - 1) (by omega) a h1, hz a (n - m) h2, hz (a + m) (n - m) h2,
        hz (a + m) (n - 1 - m) (by omega), hl (a + 1) (n - 1) h1,
        hz (a + 1) (n - 1 - m) (by omega)]
      have e : a + 1 + (n - 1 - m) = a + (n - m) := by omega
      rw [e]
      simp only [zero_add]
      rw [max_right_comm]
    · rw [ih (n - 1) (by omega) a h1, ih (n - m) (by omega) a h2, hl (a + 1) (n - 1) h1,
        hl (a + m) (n - m) h2]
      have e1 : n - 1 - m = n - m - 1 := by omega
      have e2 : a + 1 + (n - 1 - m) = a + (n - m) := by omega
      have e3 : a + m + (n - m - m) = a + (n - m) := by omega
      rw [e2, e3, e1]
      exact mpe_max_id _ _ _ _ _ _

theorem mpe_telescope (f : ℕ → ℝ) (a k : ℕ) :
    ∑ j ∈ Finset.Ico a (a + k), (f j - f (j + 1)) = f a - f (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    ring

/-- `R_t(σ) = P_t(σ) - P_{t+1}(σ)` with `P_t` the packing over the periods `t, ..., L - 1`. -/
noncomputable def mpeR (m L : ℕ) (d : ℕ → ℝ) (t : ℕ) (σ : ℝ) : ℝ :=
  mpeQ m d σ t (L - t) - mpeQ m d σ (t + 1) (L - (t + 1))

theorem mpe_R_out (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (t : ℕ) (ht : L < t + m) (σ : ℝ) :
    mpeR m L d t σ = 0 := by
  unfold mpeR
  rw [mpe_Q_zero m hm d σ t (L - t) (by omega), mpe_Q_zero m hm d σ (t + 1) _ (by omega),
    sub_zero]

theorem mpe_R_in (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (t : ℕ) (ht : t + m ≤ L) (σ : ℝ) :
    mpeR m L d t σ = max 0 (σ - ∑ j ∈ Finset.range m, d (t + j) -
      ∑ j ∈ Finset.Ico (t + 1) (t + m), mpeR m L d j σ) := by
  have hT := mpe_telescope (fun j => mpeQ m d σ j (L - j)) (t + 1) (m - 1)
  have e1 : t + 1 + (m - 1) = t + m := by omega
  rw [e1] at hT
  unfold mpeR
  rw [hT, mpe_Q_first m hm d σ (L - t) t (by omega)]
  have e2 : L - t - 1 = L - (t + 1) := by omega
  have e3 : L - t - m = L - (t + m) := by omega
  rw [e2, e3, ← max_sub_sub_right, sub_self]
  unfold mpeW
  congr 1
  ring

theorem mpe_R_eq (m L : ℕ) (d : ℕ → ℝ) (t : ℕ) :
    reversedFirstExpiry m (L - t) (fun i => d (t + i)) = mpeR m L d t := by
  funext σ
  unfold reversedFirstExpiry mpeR mpeQ
  have e : L - t - 1 = L - (t + 1) := by omega
  have e2 : (fun i => d (t + (i + 1))) = (fun i => d (t + 1 + i)) := by
    funext i; congr 1; omega
  rw [e, e2]

/-- Marks in values `{0, 1}` that are pairwise separated inside a finite set sum to `0` (all
zero) or to `1`. -/
theorem mpe_marks_sum (W : Finset ℕ) (M : ℕ → ℝ) (hM : ∀ j ∈ W, M j = 0 ∨ M j = 1)
    (hsep : ∀ j ∈ W, ∀ j' ∈ W, j < j' → M j = 1 → M j' = 0) :
    (∑ j ∈ W, M j = 0 ∧ ∀ j ∈ W, M j = 0) ∨ ∑ j ∈ W, M j = 1 := by
  by_cases hex : ∃ j ∈ W, M j = 1
  · right
    obtain ⟨j0, hj0, h1⟩ := hex
    rw [Finset.sum_eq_single_of_mem j0 hj0]
    · exact h1
    · intro j hj hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases hM j hj with h0 | h1'
        · exact h0
        · have := hsep j hj j0 hj0 hlt h1'
          rw [this] at h1
          norm_num at h1
      · exact hsep j0 hj0 j hj hgt h1
  · left
    push Not at hex
    have hall : ∀ j ∈ W, M j = 0 := fun j hj => (hM j hj).resolve_right (hex j hj)
    exact ⟨Finset.sum_eq_zero hall, hall⟩

/-- A function that is affine with slope `c` on a right neighbourhood of `s` has right
derivative `c` at `s`. -/
theorem mpe_deriv_eq (f : ℝ → ℝ) (s c : ℝ)
    (h : ∀ᶠ σ in 𝓝[≥] s, f σ = f s + c * (σ - s)) :
    derivWithin f (Set.Ici s) s = c := by
  have h1 : HasDerivWithinAt (fun σ => f s + c * (σ - s)) c (Set.Ici s) s := by
    have := (((hasDerivAt_id' s).sub_const s).const_mul c).const_add (f s)
    simpa using this.hasDerivWithinAt
  have h2 : HasDerivWithinAt f c (Set.Ici s) s :=
    h1.congr_of_eventuallyEq h (by simp)
  exact h2.derivWithin (uniqueDiffWithinAt_Ici s)

/-- Step 2 (marks), by backward induction on the date. -/
theorem mpe_marks (m L : ℕ) (hm : 1 ≤ m) (Rf : ℕ → ℝ → ℝ) (Zs : ℕ → ℝ) (s : ℝ)
    (M : ℕ → ℝ) (hMd : ∀ t, M t = derivWithin (Rf t) (Set.Ici s) s)
    (hout : ∀ t, L < t + m → ∀ σ, Rf t σ = 0)
    (hin : ∀ t, t + m ≤ L → ∀ σ,
      Rf t σ = max 0 (σ - Zs t - ∑ j ∈ Finset.Ico (t + 1) (t + m), Rf j σ)) :
    ∀ n t, L - t = n → (M t = 0 ∨ M t = 1) ∧
      (∀ᶠ σ in 𝓝[≥] s, Rf t σ = Rf t s + M t * (σ - s)) ∧
      (M t = 1 → 0 ≤ s - Zs t - ∑ j ∈ Finset.Ico (t + 1) (t + m), Rf j s ∧
        ∀ j, t < j → j < t + m → M j = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t htn
  rcases Nat.lt_or_ge L (t + m) with ht | ht
  · -- no complete window starts at `t`
    have hz : Rf t = fun _ => 0 := funext (hout t ht)
    have hM0 : M t = 0 := by rw [hMd, hz]; simp
    refine ⟨Or.inl hM0, Eventually.of_forall (fun σ => ?_), fun h1 => ?_⟩
    · rw [hout t ht σ, hout t ht s, hM0]; ring
    · rw [hM0] at h1; norm_num at h1
  · set W := Finset.Ico (t + 1) (t + m) with hW
    have IH : ∀ j ∈ W, (M j = 0 ∨ M j = 1) ∧
        (∀ᶠ σ in 𝓝[≥] s, Rf j σ = Rf j s + M j * (σ - s)) ∧
        (M j = 1 → 0 ≤ s - Zs j - ∑ i ∈ Finset.Ico (j + 1) (j + m), Rf i s ∧
          ∀ j', j < j' → j' < j + m → M j' = 0) := by
      intro j hj
      rw [hW, Finset.mem_Ico] at hj
      exact ih (L - j) (by omega) j rfl
    have hsum := mpe_marks_sum W M (fun j hj => (IH j hj).1)
      (fun j hj j' hj' hlt h1 => ((IH j hj).2.2 h1).2 j' hlt
        (by rw [hW, Finset.mem_Ico] at hj hj'; omega))
    have hc01 : 0 ≤ 1 - ∑ j ∈ W, M j ∧ 1 - ∑ j ∈ W, M j ≤ 1 := by
      rcases hsum with h | h
      · rw [h.1]; norm_num
      · rw [h]; norm_num
    have hg : ∀ᶠ σ in 𝓝[≥] s, σ - Zs t - ∑ j ∈ W, Rf j σ =
        (s - Zs t - ∑ j ∈ W, Rf j s) + (1 - ∑ j ∈ W, M j) * (σ - s) := by
      have hall : ∀ᶠ σ in 𝓝[≥] s, ∀ j ∈ W, Rf j σ = Rf j s + M j * (σ - s) :=
        (Filter.eventually_all_finset W).2 (fun j hj => (IH j hj).2.1)
      filter_upwards [hall] with σ hσ
      rw [Finset.sum_congr rfl hσ, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    have hRt := hin t ht
    rcases le_or_gt 0 (s - Zs t - ∑ j ∈ W, Rf j s) with hg0 | hg0
    · -- the inner value is nonnegative: slope `1 - ∑ M_j`
      have hev : ∀ᶠ σ in 𝓝[≥] s, Rf t σ = Rf t s + (1 - ∑ j ∈ W, M j) * (σ - s) := by
        filter_upwards [hg, self_mem_nhdsWithin] with σ hσ hσs
        have hσs' : s ≤ σ := hσs
        have hpos : 0 ≤ (1 - ∑ j ∈ W, M j) * (σ - s) :=
          mul_nonneg hc01.1 (by linarith)
        rw [hRt σ, hRt s, hσ, max_eq_right hg0, max_eq_right (by linarith)]
      have hMt : M t = 1 - ∑ j ∈ W, M j := by
        rw [hMd]; exact mpe_deriv_eq (Rf t) s _ hev
      refine ⟨?_, ?_, ?_⟩
      · rcases hsum with h | h
        · right; rw [hMt, h.1]; ring
        · left; rw [hMt, h]; ring
      · rw [hMt]; exact hev
      · intro hM1
        refine ⟨hg0, fun j hj1 hj2 => ?_⟩
        rcases hsum with h | h
        · exact h.2 j (by rw [hW, Finset.mem_Ico]; omega)
        · rw [hMt, h] at hM1; norm_num at hM1
    · -- the inner value is negative: `R_t` vanishes near `s`
      have hev : ∀ᶠ σ in 𝓝[≥] s, Rf t σ = Rf t s + 0 * (σ - s) := by
        filter_upwards [hg, Ico_mem_nhdsGE
          (show s < s - (s - Zs t - ∑ j ∈ W, Rf j s) by linarith)] with σ hσ hσI
        obtain ⟨hσ1, hσ2⟩ := hσI
        have hle : (1 - ∑ j ∈ W, M j) * (σ - s) ≤ σ - s := by
          have := mul_le_mul_of_nonneg_right hc01.2 (by linarith : (0 : ℝ) ≤ σ - s)
          linarith
        rw [hRt σ, hRt s, hσ, max_eq_left hg0.le, max_eq_left (by linarith)]
        ring
      have hMt : M t = 0 := by
        rw [hMd]; exact mpe_deriv_eq (Rf t) s 0 hev
      refine ⟨Or.inl hMt, by rw [hMt]; exact hev, fun h1 => ?_⟩
      rw [hMt] at h1; norm_num at h1

/-! ## Pathwise facts for a reversed store of any length -/

theorem mpe_mark_facts (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → ℝ) (s : ℝ) :
    (reversedFirstMark m n d s (s + 1) = 0 ∨ reversedFirstMark m n d s (s + 1) = 1) ∧
    (∀ᶠ σ in 𝓝[≥] s, reversedFirstExpiry m n d σ =
      reversedFirstExpiry m n d s + reversedFirstMark m n d s (s + 1) * (σ - s)) := by
  have hE : reversedFirstExpiry m n d = mpeR m n d 0 := by
    have h := mpe_R_eq m n d 0
    simp only [Nat.sub_zero, zero_add] at h
    exact h
  have hmk := mpe_marks m n hm (mpeR m n d) (fun t => ∑ j ∈ Finset.range m, d (t + j)) s
    (fun t => derivWithin (mpeR m n d t) (Set.Ici s) s) (fun t => rfl)
    (fun t ht σ => mpe_R_out m n hm d t ht σ) (fun t ht σ => mpe_R_in m n hm d t ht σ)
    (n - 0) 0 rfl
  have hM : reversedFirstMark m n d s (s + 1) = derivWithin (mpeR m n d 0) (Set.Ici s) s := by
    unfold reversedFirstMark
    rw [if_pos (lt_add_one s), hE]
  rw [hM, hE]
  exact ⟨hmk.1, hmk.2.1⟩

theorem mpe_R_all_nonneg (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (t : ℕ) (σ : ℝ) :
    0 ≤ mpeR m L d t σ := by
  rcases Nat.lt_or_ge L (t + m) with ht | ht
  · rw [mpe_R_out m L hm d t ht σ]
  · rw [mpe_R_in m L hm d t ht σ]; exact le_max_left _ _

theorem mpe_R_nonneg (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → ℝ) (σ : ℝ) :
    0 ≤ reversedFirstExpiry m n d σ := by
  have h := mpe_R_eq m n d 0
  simp only [Nat.sub_zero, zero_add] at h
  rw [show reversedFirstExpiry m n d = mpeR m n d 0 from h]
  exact mpe_R_all_nonneg m n hm d 0 σ

theorem mpe_R_le (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k) (σ : ℝ)
    (hσ : 0 ≤ σ) : reversedFirstExpiry m n d σ ≤ σ := by
  have h := mpe_R_eq m n d 0
  simp only [Nat.sub_zero, zero_add] at h
  rw [show reversedFirstExpiry m n d = mpeR m n d 0 from h]
  rcases Nat.lt_or_ge n (0 + m) with ht | ht
  · rw [mpe_R_out m n hm d 0 ht σ]; exact hσ
  · rw [mpe_R_in m n hm d 0 ht σ]
    have h1 : 0 ≤ ∑ j ∈ Finset.range m, d (0 + j) := Finset.sum_nonneg (fun j _ => hd _)
    have h2 : 0 ≤ ∑ j ∈ Finset.Ico (0 + 1) (0 + m), mpeR m n d j σ :=
      Finset.sum_nonneg (fun j _ => mpe_R_all_nonneg m n hm d j σ)
    exact max_le hσ (by linarith)

/-- The reversed-store expiries telescope to the packing value. -/
theorem mpe_sum_R (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (d : ℕ → ℝ) (σ : ℝ) :
    ∑ t ∈ Finset.range L, reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ =
      packing m L d (fun _ => σ) := by
  have h1 : ∀ t, reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ = mpeR m L d t σ := by
    intro t; rw [mpe_R_eq]
  rw [Finset.sum_congr rfl (fun t _ => h1 t)]
  have hT : ∑ j ∈ Finset.Ico 0 L, (mpeQ m d σ j (L - j) - mpeQ m d σ (j + 1) (L - (j + 1))) =
      mpeQ m d σ 0 (L - 0) - mpeQ m d σ L (L - L) := by
    have := mpe_telescope (fun j => mpeQ m d σ j (L - j)) 0 L
    rw [zero_add] at this
    exact this
  rw [Finset.range_eq_Ico]
  unfold mpeR
  rw [hT, mpe_Q_zero m hm d σ L (L - L) (by omega), sub_zero]
  unfold mpeQ
  simp only [Nat.sub_zero, zero_add]

/-- Along `s + 1/(j+1)`, the scaled increments of a function that is affine with slope `c` just
to the right of `s` are eventually `c`. -/
theorem mpe_seq_lim (f : ℝ → ℝ) (s c : ℝ) (h : ∀ᶠ σ in 𝓝[≥] s, f σ = f s + c * (σ - s)) :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) * (f (s + 1 / ((j : ℝ) + 1)) - f s)) atTop (𝓝 c) := by
  have ht : Tendsto (fun j : ℕ => s + 1 / ((j : ℝ) + 1)) atTop (𝓝[≥] s) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add s
      simpa using this
    · exact Eventually.of_forall (fun j => by
        have : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
        simp only [Set.mem_Ici]; linarith)
  have hev := ht.eventually h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with j hj
  rw [hj]
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- The difference quotient of the packing value tends to the sum of the marks. -/
theorem mpe_slope_lim (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (d : ℕ → ℝ) (s : ℝ) :
    Tendsto (fun σ => (packing m L d (fun _ => σ) - packing m L d (fun _ => s)) / (σ - s))
      (𝓝[>] s)
      (𝓝 (∑ t ∈ Finset.range L, reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1))) := by
  have hall : ∀ᶠ σ in 𝓝[≥] s, ∀ t ∈ Finset.range L,
      reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ =
        reversedFirstExpiry m (L - t) (fun i => d (t + i)) s +
          reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1) * (σ - s) :=
    (Filter.eventually_all_finset _).2
      (fun t _ => (mpe_mark_facts m hm (L - t) (fun i => d (t + i)) s).2)
  have hall' := hall.filter_mono (nhdsWithin_mono s Set.Ioi_subset_Ici_self)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hall', self_mem_nhdsWithin] with σ hσ hσs
  have hne : σ - s ≠ 0 := sub_ne_zero.2 (Set.mem_Ioi.1 hσs).ne'
  rw [← mpe_sum_R m hm L d σ, ← mpe_sum_R m hm L d s, Finset.sum_congr rfl hσ,
    Finset.sum_add_distrib, ← Finset.sum_mul, add_sub_cancel_left, mul_div_assoc,
    div_self hne, mul_one]

/-! ## Measurability -/

/-! ## New pathwise facts: splitting at a clearing demand, left marks, convexity -/

/-- `P_n` at the constant target is convex in the target. -/
theorem mpe_packing_convex (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (n : ℕ) :
    ConvexOn ℝ Set.univ (fun u : ℝ => packing m n d (fun _ => u)) := by
  have hc := ((packing_recursion m hm d).2.2 n).1
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have := hc.2 (Set.mem_univ (fun _ : ℕ => x)) (Set.mem_univ (fun _ : ℕ => y)) ha hb hab
  have e : (a • (fun _ : ℕ => x) + b • (fun _ : ℕ => y)) = fun _ => a • x + b • y := by
    funext i; simp
  rw [e] at this
  exact this

/-- Dropping leading periods lowers the packing value. -/
theorem mpe_Q_start_mono (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) (b : ℕ) :
    ∀ j a, mpeQ m d σ (a + j) (b - (a + j)) ≤ mpeQ m d σ a (b - a) := by
  intro j
  induction j with
  | zero => intro a; simp
  | succ j ih =>
    intro a
    have h1 : mpeQ m d σ (a + (j + 1)) (b - (a + (j + 1))) ≤
        mpeQ m d σ (a + 1) (b - (a + 1)) := by
      have := ih (a + 1)
      rwa [show a + 1 + j = a + (j + 1) by omega] at this
    refine h1.trans ?_
    rcases Nat.lt_or_ge (b - a) m with hb | hb
    · rw [mpe_Q_zero m hm d σ a _ hb, mpe_Q_zero m hm d σ (a + 1) _ (by omega)]
    · rw [mpe_Q_first m hm d σ (b - a) a hb, show b - a - 1 = b - (a + 1) by omega]
      exact le_max_left _ _

/-- A demand `d τ ≥ σ` splits the packing value: no window with positive surplus contains `τ`. -/
theorem mpe_split (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (σ : ℝ) (τ b : ℕ)
    (hτ : σ ≤ d τ) (hτb : τ < b) :
    ∀ r a, a + r = τ + 1 → mpeQ m d σ a (b - a) =
      mpeQ m d σ a (τ - a) + mpeQ m d σ (τ + 1) (b - (τ + 1)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro a har
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have ha : a = τ + 1 := by omega
    subst ha
    rw [show τ - (τ + 1) = 0 by omega, mpe_Q_zero m hm d σ _ 0 (by omega), zero_add]
  · rcases Nat.lt_or_ge (b - a) m with hb | hb
    · rw [mpe_Q_zero m hm d σ a _ hb, mpe_Q_zero m hm d σ a (τ - a) (by omega),
        mpe_Q_zero m hm d σ (τ + 1) _ (by omega), add_zero]
    · have IH1 := ih (r - 1) (by omega) (a + 1) (by omega)
      rw [mpe_Q_first m hm d σ (b - a) a hb, show b - a - 1 = b - (a + 1) by omega, IH1]
      rcases Nat.lt_or_ge τ (a + m) with ham | ham
      · have hW : mpeW m d σ a ≤ 0 := by
          unfold mpeW
          have hmem : τ - a ∈ Finset.range m := Finset.mem_range.2 (by omega)
          have h1 : d (a + (τ - a)) ≤ ∑ j ∈ Finset.range m, d (a + j) :=
            Finset.single_le_sum (fun j _ => hd (a + j)) hmem
          rw [show a + (τ - a) = τ by omega] at h1
          linarith
        have hQ : mpeQ m d σ (a + m) (b - a - m) ≤ mpeQ m d σ (τ + 1) (b - (τ + 1)) := by
          have := mpe_Q_start_mono m hm d σ b (a + m - (τ + 1)) (τ + 1)
          rw [show τ + 1 + (a + m - (τ + 1)) = a + m by omega] at this
          rwa [show b - a - m = b - (a + m) by omega]
        rw [mpe_Q_zero m hm d σ (a + 1) (τ - (a + 1)) (by omega),
          mpe_Q_zero m hm d σ a (τ - a) (by omega)]
        simp only [zero_add]
        exact max_eq_left (by linarith)
      · have IH2 := ih (r - m) (by omega) (a + m) (by omega)
        rw [show b - a - m = b - (a + m) by omega, IH2, mpe_Q_first m hm d σ (τ - a) a (by omega),
          show τ - a - 1 = τ - (a + 1) by omega, show τ - a - m = τ - (a + m) by omega,
          ← max_add_add_right]
        congr 1
        ring

/-- Below a clearing demand, the block reversed store from `t` and the cycle reversed store
from `t` have the same expiry on the first date. -/
theorem mpe_cycle_R (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (σ : ℝ) (t N n : ℕ)
    (hN : 1 ≤ N) (hNn : t + N ≤ n) (hτ : σ ≤ d (t + N - 1)) :
    reversedFirstExpiry m (n - t) (fun i => d (t + i)) σ =
      reversedFirstExpiry m N (fun i => d (t + i)) σ := by
  have e1 := congrFun (mpe_R_eq m n d t) σ
  have e2 := congrFun (mpe_R_eq m (t + N) d t) σ
  rw [show t + N - t = N by omega] at e2
  rw [e1, e2]
  unfold mpeR
  have s1 := mpe_split m hm d hd σ (t + N - 1) n hτ (by omega) (t + N - t) t (by omega)
  have s2 := mpe_split m hm d hd σ (t + N - 1) n hτ (by omega) (t + N - (t + 1)) (t + 1)
    (by omega)
  have s3 := mpe_split m hm d hd σ (t + N - 1) (t + N) hτ (by omega) (t + N - t) t (by omega)
  have s4 := mpe_split m hm d hd σ (t + N - 1) (t + N) hτ (by omega) (t + N - (t + 1)) (t + 1)
    (by omega)
  rw [s1, s2, s3, s4]
  ring

/-- The same for the marks, at a level `y ≤ z` when the clearing demand is at least `z`. -/
theorem mpe_cycle_M (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (z y : ℝ)
    (hyz : y ≤ z) (t N n : ℕ) (hN : 1 ≤ N) (hNn : t + N ≤ n) (hτ : z ≤ d (t + N - 1)) :
    reversedFirstMark m (n - t) (fun i => d (t + i)) y z =
      reversedFirstMark m N (fun i => d (t + i)) y z := by
  have heq : ∀ σ, σ ≤ z → reversedFirstExpiry m (n - t) (fun i => d (t + i)) σ =
      reversedFirstExpiry m N (fun i => d (t + i)) σ :=
    fun σ hσ => mpe_cycle_R m hm d hd σ t N n hN hNn (hσ.trans hτ)
  unfold reversedFirstMark
  split_ifs with hlt
  · apply Filter.EventuallyEq.derivWithin_eq
    · filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds hlt)] with σ hσ
      exact heq σ hσ
    · exact heq y hyz
  · apply derivWithin_congr
    · intro σ hσ; exact heq σ (le_trans hσ hyz)
    · exact heq y hyz

/-- A function that is affine with slope `c` on a left neighbourhood of `s` has left
derivative `c` at `s`. -/
theorem mpe_deriv_eq_left (f : ℝ → ℝ) (s c : ℝ)
    (h : ∀ᶠ σ in 𝓝[≤] s, f σ = f s + c * (σ - s)) :
    derivWithin f (Set.Iic s) s = c := by
  have h1 : HasDerivWithinAt (fun σ => f s + c * (σ - s)) c (Set.Iic s) s := by
    have := (((hasDerivAt_id' s).sub_const s).const_mul c).const_add (f s)
    simpa using this.hasDerivWithinAt
  have h2 : HasDerivWithinAt f c (Set.Iic s) s :=
    h1.congr_of_eventuallyEq h (by simp)
  exact h2.derivWithin (uniqueDiffWithinAt_Iic s)

/-- Left marks, by backward induction on the date. -/
theorem mpe_marks_left (m L : ℕ) (hm : 1 ≤ m) (Rf : ℕ → ℝ → ℝ) (Zs : ℕ → ℝ) (s : ℝ)
    (M : ℕ → ℝ) (hMd : ∀ t, M t = derivWithin (Rf t) (Set.Iic s) s)
    (hout : ∀ t, L < t + m → ∀ σ, Rf t σ = 0)
    (hin : ∀ t, t + m ≤ L → ∀ σ,
      Rf t σ = max 0 (σ - Zs t - ∑ j ∈ Finset.Ico (t + 1) (t + m), Rf j σ)) :
    ∀ n t, L - t = n → (M t = 0 ∨ M t = 1) ∧
      (∀ᶠ σ in 𝓝[≤] s, Rf t σ = Rf t s + M t * (σ - s)) ∧
      (M t = 1 → ∀ j, t < j → j < t + m → M j = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t htn
  rcases Nat.lt_or_ge L (t + m) with ht | ht
  · have hz : Rf t = fun _ => 0 := funext (hout t ht)
    have hM0 : M t = 0 := by rw [hMd, hz]; simp
    refine ⟨Or.inl hM0, Eventually.of_forall (fun σ => ?_), fun h1 => ?_⟩
    · rw [hout t ht σ, hout t ht s, hM0]; ring
    · rw [hM0] at h1; norm_num at h1
  · set W := Finset.Ico (t + 1) (t + m) with hW
    have IH : ∀ j ∈ W, (M j = 0 ∨ M j = 1) ∧
        (∀ᶠ σ in 𝓝[≤] s, Rf j σ = Rf j s + M j * (σ - s)) ∧
        (M j = 1 → ∀ j', j < j' → j' < j + m → M j' = 0) := by
      intro j hj
      rw [hW, Finset.mem_Ico] at hj
      exact ih (L - j) (by omega) j rfl
    have hsum := mpe_marks_sum W M (fun j hj => (IH j hj).1)
      (fun j hj j' hj' hlt h1 => (IH j hj).2.2 h1 j' hlt
        (by rw [hW, Finset.mem_Ico] at hj hj'; omega))
    have hc01 : 0 ≤ 1 - ∑ j ∈ W, M j ∧ 1 - ∑ j ∈ W, M j ≤ 1 := by
      rcases hsum with h | h
      · rw [h.1]; norm_num
      · rw [h]; norm_num
    have hg : ∀ᶠ σ in 𝓝[≤] s, σ - Zs t - ∑ j ∈ W, Rf j σ =
        (s - Zs t - ∑ j ∈ W, Rf j s) + (1 - ∑ j ∈ W, M j) * (σ - s) := by
      have hall : ∀ᶠ σ in 𝓝[≤] s, ∀ j ∈ W, Rf j σ = Rf j s + M j * (σ - s) :=
        (Filter.eventually_all_finset W).2 (fun j hj => (IH j hj).2.1)
      filter_upwards [hall] with σ hσ
      rw [Finset.sum_congr rfl hσ, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    have hRt := hin t ht
    rcases lt_or_ge 0 (s - Zs t - ∑ j ∈ W, Rf j s) with hg0 | hg0
    · have hev : ∀ᶠ σ in 𝓝[≤] s, Rf t σ = Rf t s + (1 - ∑ j ∈ W, M j) * (σ - s) := by
        filter_upwards [hg, Ioc_mem_nhdsLE
          (show s - (s - Zs t - ∑ j ∈ W, Rf j s) < s by linarith)] with σ hσ hσI
        obtain ⟨hσ1, hσ2⟩ := hσI
        have hle : σ - s ≤ (1 - ∑ j ∈ W, M j) * (σ - s) := by
          have := mul_le_mul_of_nonpos_right hc01.2 (by linarith : σ - s ≤ 0)
          linarith
        rw [hRt σ, hRt s, hσ, max_eq_right hg0.le, max_eq_right (by linarith)]
      have hMt : M t = 1 - ∑ j ∈ W, M j := by
        rw [hMd]; exact mpe_deriv_eq_left (Rf t) s _ hev
      refine ⟨?_, ?_, ?_⟩
      · rcases hsum with h | h
        · right; rw [hMt, h.1]; ring
        · left; rw [hMt, h]; ring
      · rw [hMt]; exact hev
      · intro hM1 j hj1 hj2
        rcases hsum with h | h
        · exact h.2 j (by rw [hW, Finset.mem_Ico]; omega)
        · rw [hMt, h] at hM1; norm_num at hM1
    · have hev : ∀ᶠ σ in 𝓝[≤] s, Rf t σ = Rf t s + 0 * (σ - s) := by
        filter_upwards [hg, self_mem_nhdsWithin] with σ hσ hσs
        have hσs' : σ ≤ s := hσs
        have hneg : (1 - ∑ j ∈ W, M j) * (σ - s) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hc01.1 (by linarith)
        rw [hRt σ, hRt s, hσ, max_eq_left hg0, max_eq_left (by linarith)]
        ring
      have hMt : M t = 0 := by
        rw [hMd]; exact mpe_deriv_eq_left (Rf t) s 0 hev
      refine ⟨Or.inl hMt, by rw [hMt]; exact hev, fun h1 => ?_⟩
      rw [hMt] at h1; norm_num at h1

theorem mpe_mark_facts_left (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → ℝ) (s : ℝ) :
    (derivWithin (reversedFirstExpiry m n d) (Set.Iic s) s = 0 ∨
      derivWithin (reversedFirstExpiry m n d) (Set.Iic s) s = 1) ∧
    (∀ᶠ σ in 𝓝[≤] s, reversedFirstExpiry m n d σ = reversedFirstExpiry m n d s +
      derivWithin (reversedFirstExpiry m n d) (Set.Iic s) s * (σ - s)) := by
  have hE : reversedFirstExpiry m n d = mpeR m n d 0 := by
    have h := mpe_R_eq m n d 0
    simp only [Nat.sub_zero, zero_add] at h
    exact h
  have hmk := mpe_marks_left m n hm (mpeR m n d) (fun t => ∑ j ∈ Finset.range m, d (t + j)) s
    (fun t => derivWithin (mpeR m n d t) (Set.Iic s) s) (fun t => rfl)
    (fun t ht σ => mpe_R_out m n hm d t ht σ) (fun t ht σ => mpe_R_in m n hm d t ht σ)
    (n - 0) 0 rfl
  rw [hE]
  exact ⟨hmk.1, hmk.2.1⟩

/-- Every mark is `0` or `1`. -/
theorem mpe_mark01 (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → ℝ) (y z : ℝ) :
    reversedFirstMark m n d y z = 0 ∨ reversedFirstMark m n d y z = 1 := by
  by_cases h : y < z
  · have := (mpe_mark_facts m hm n d y).1
    unfold reversedFirstMark at this ⊢
    rw [if_pos (lt_add_one y)] at this
    rw [if_pos h]
    exact this
  · unfold reversedFirstMark
    rw [if_neg h]
    exact (mpe_mark_facts_left m hm n d y).1

/-- Convexity and a right slope `c` at `y` give `f y - f s ≤ c (y - s)` for every `s`. -/
theorem mpe_cvx_right (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) (y c : ℝ)
    (hloc : ∀ᶠ σ in 𝓝[≥] y, f σ = f y + c * (σ - y)) (s : ℝ) :
    f y - f s ≤ c * (y - s) := by
  have hloc' := hloc.filter_mono (nhdsWithin_mono y Set.Ioi_subset_Ici_self)
  rcases lt_trichotomy s y with hsy | hsy | hsy
  · obtain ⟨σ, hσ, hσy⟩ := (hloc'.and self_mem_nhdsWithin).exists
    have hσy' : y < σ := hσy
    have h1 := hf.slope_mono_adjacent (Set.mem_univ s) (Set.mem_univ σ) hsy hσy'
    rw [hσ, show f y + c * (σ - y) - f y = c * (σ - y) by ring,
      mul_div_assoc, div_self (by linarith), mul_one, div_le_iff₀ (by linarith)] at h1
    exact h1
  · rw [hsy]; simp
  · obtain ⟨σ, ⟨hσ, hσy⟩, hσs⟩ := ((hloc'.and self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (Iic_mem_nhds hsy))).exists
    have hσy' : y < σ := hσy
    have hσs' : σ ≤ s := hσs
    have h1 := hf.secant_mono (Set.mem_univ y) (Set.mem_univ σ) (Set.mem_univ s)
      (ne_of_gt hσy') (ne_of_gt hsy) hσs'
    rw [hσ, show f y + c * (σ - y) - f y = c * (σ - y) by ring,
      mul_div_assoc, div_self (by linarith), mul_one, le_div_iff₀ (by linarith)] at h1
    linarith

/-- Convexity and a left slope `c` at `y` give `f y - f s ≤ c (y - s)` for `s ≤ y`. -/
theorem mpe_cvx_left (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) (y c : ℝ)
    (hloc : ∀ᶠ σ in 𝓝[≤] y, f σ = f y + c * (σ - y)) (s : ℝ) (hs : s ≤ y) :
    f y - f s ≤ c * (y - s) := by
  rcases eq_or_lt_of_le hs with hsy | hsy
  · rw [hsy]; simp
  · have hloc' := hloc.filter_mono (nhdsWithin_mono y Set.Iio_subset_Iic_self)
    obtain ⟨σ, hσ, hσs⟩ := (hloc'.and (Ico_mem_nhdsLT hsy)).exists
    obtain ⟨hσ1, hσ2⟩ := hσs
    have h1 := hf.secant_mono (Set.mem_univ y) (Set.mem_univ s) (Set.mem_univ σ)
      (ne_of_lt hsy) (ne_of_lt hσ2) hσ1
    rw [hσ, show f y + c * (σ - y) - f y = c * (σ - y) by ring,
      mul_div_assoc, div_self (by linarith), mul_one, div_le_iff_of_neg (by linarith)] at h1
    linarith

/-- `P_n` is affine just to the right of `y < z` with slope the sum of the block marks. -/
theorem mpe_P_right (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (d : ℕ → ℝ) (y z : ℝ) (hyz : y < z) :
    ∀ᶠ σ in 𝓝[≥] y, packing m L d (fun _ => σ) = packing m L d (fun _ => y) +
      (∑ t ∈ Finset.range L, reversedFirstMark m (L - t) (fun i => d (t + i)) y z) * (σ - y) := by
  have hall : ∀ᶠ σ in 𝓝[≥] y, ∀ t ∈ Finset.range L,
      reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ =
        reversedFirstExpiry m (L - t) (fun i => d (t + i)) y +
          reversedFirstMark m (L - t) (fun i => d (t + i)) y z * (σ - y) := by
    refine (Filter.eventually_all_finset _).2 (fun t _ => ?_)
    have h := (mpe_mark_facts m hm (L - t) (fun i => d (t + i)) y).2
    have e : reversedFirstMark m (L - t) (fun i => d (t + i)) y (y + 1) =
        reversedFirstMark m (L - t) (fun i => d (t + i)) y z := by
      unfold reversedFirstMark; rw [if_pos (lt_add_one y), if_pos hyz]
    rwa [e] at h
  filter_upwards [hall] with σ hσ
  rw [← mpe_sum_R m hm L d σ, ← mpe_sum_R m hm L d y, Finset.sum_congr rfl hσ,
    Finset.sum_add_distrib, ← Finset.sum_mul]

/-- `P_n` is affine just to the left of `y ≥ z` with slope the sum of the block marks. -/
theorem mpe_P_left (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (d : ℕ → ℝ) (y z : ℝ) (hyz : ¬ y < z) :
    ∀ᶠ σ in 𝓝[≤] y, packing m L d (fun _ => σ) = packing m L d (fun _ => y) +
      (∑ t ∈ Finset.range L, reversedFirstMark m (L - t) (fun i => d (t + i)) y z) * (σ - y) := by
  have hall : ∀ᶠ σ in 𝓝[≤] y, ∀ t ∈ Finset.range L,
      reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ =
        reversedFirstExpiry m (L - t) (fun i => d (t + i)) y +
          reversedFirstMark m (L - t) (fun i => d (t + i)) y z * (σ - y) := by
    refine (Filter.eventually_all_finset _).2 (fun t _ => ?_)
    have h := (mpe_mark_facts_left m hm (L - t) (fun i => d (t + i)) y).2
    unfold reversedFirstMark; rw [if_neg hyz]
    exact h
  filter_upwards [hall] with σ hσ
  rw [← mpe_sum_R m hm L d σ, ← mpe_sum_R m hm L d y, Finset.sum_congr rfl hσ,
    Finset.sum_add_distrib, ← Finset.sum_mul]

/-- Pathwise subgradient bound for `P_n` at `y ≤ z`. -/
theorem mpe_P_sub (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (d : ℕ → ℝ) (y z s : ℝ) (hyz : y ≤ z)
    (hs : s ≤ z) :
    packing m L d (fun _ => y) - packing m L d (fun _ => s) ≤
      (∑ t ∈ Finset.range L, reversedFirstMark m (L - t) (fun i => d (t + i)) y z) * (y - s) := by
  have hcv := mpe_packing_convex m hm d L
  by_cases hlt : y < z
  · exact mpe_cvx_right (fun u => packing m L d (fun _ => u)) hcv y _
      (mpe_P_right m hm L d y z hlt) s
  · have hyz' : y = z := le_antisymm hyz (not_lt.1 hlt)
    exact mpe_cvx_left (fun u => packing m L d (fun _ => u)) hcv y _
      (mpe_P_left m hm L d y z hlt) s (hyz' ▸ hs)

theorem mpe_packing_succ_ge (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (n : ℕ) :
    packing m n d y ≤ packing m (n + 1) d y := by
  have pr := packing_recursion m hm d
  rcases Nat.lt_or_ge (n + 1) m with h1 | h1
  · rw [pr.1 y n (by omega), pr.1 y (n + 1) h1]
  · rw [pr.2.1 y (n + 1) h1, show n + 1 - 1 = n by omega]; exact le_max_left _ _

theorem mpe_packing_mono_n (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (k n : ℕ) (hkn : k ≤ n) :
    packing m k d y ≤ packing m n d y := by
  induction n with
  | zero => rw [Nat.le_zero.1 hkn]
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact (ih (by omega)).trans (mpe_packing_succ_ge m hm d y n)
    · rw [show k = n + 1 by omega]

/-- Raising the target from `s` to `s'` raises `P_n` by at most `s' - s` per demand below `s'`. -/
theorem mpe_count_bound (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (s s' : ℝ)
    (hs : 0 ≤ s) (hss : s ≤ s') : ∀ n,
    packing m n d (fun _ => s') - packing m n d (fun _ => s) ≤
      (s' - s) * ∑ t ∈ Finset.range n, (if d t < s' then (1 : ℝ) else 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have pr := packing_recursion m hm d
  have hK : ∀ k, 0 ≤ ∑ t ∈ Finset.range k, (if d t < s' then (1 : ℝ) else 0) :=
    fun k => Finset.sum_nonneg (fun t _ => by split_ifs <;> norm_num)
  have hKmono : ∀ k l, k ≤ l → ∑ t ∈ Finset.range k, (if d t < s' then (1 : ℝ) else 0) ≤
      ∑ t ∈ Finset.range l, (if d t < s' then (1 : ℝ) else 0) := fun k l hkl =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hkl)
      (fun t _ _ => by split_ifs <;> norm_num)
  have hds : 0 ≤ s' - s := by linarith
  rcases Nat.lt_or_ge n m with hn | hn
  · rw [pr.1 _ n hn, pr.1 _ n hn, sub_self]
    exact mul_nonneg hds (hK n)
  · rw [pr.2.1 _ n hn, pr.2.1 _ n hn]
    have hA := ih (n - 1) (by omega)
    have hB := ih (n - m) (by omega)
    have hK1 := mul_le_mul_of_nonneg_left (hKmono (n - 1) n (by omega)) hds
    simp only [windowSurplus]
    by_cases hex : ∃ t ∈ Finset.Ico (n - m) n, d t < s'
    · obtain ⟨t0, ht0, hlt⟩ := hex
      have hKB : ∑ t ∈ Finset.range (n - m), (if d t < s' then (1 : ℝ) else 0) + 1 ≤
          ∑ t ∈ Finset.range n, (if d t < s' then (1 : ℝ) else 0) := by
        rw [← Finset.sum_range_add_sum_Ico _ (show n - m ≤ n by omega)]
        have : 1 ≤ ∑ t ∈ Finset.Ico (n - m) n, (if d t < s' then (1 : ℝ) else 0) := by
          have := Finset.single_le_sum (f := fun t => if d t < s' then (1 : ℝ) else 0)
            (fun t _ => by split_ifs <;> norm_num) ht0
          simpa [hlt] using this
        linarith
      have hK2 := mul_le_mul_of_nonneg_left hKB hds
      refine (max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · linarith
      · nlinarith
    · push Not at hex
      have hZ : s' ≤ ∑ j ∈ Finset.range m, d (n - m + j) := by
        have h0 : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.2 (by omega)
        have := Finset.single_le_sum (fun j _ => hd (n - m + j)) h0
        have h2 := hex (n - m + 0) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        linarith
      have hmono := mpe_packing_mono_n m hm d (fun _ => s') (n - m) (n - 1) (by omega)
      rw [max_eq_left (by linarith)]
      have := le_max_left (packing m (n - 1) d (fun _ => s))
        (packing m (n - m) d (fun _ => s) + (s - ∑ j ∈ Finset.range m, d (n - m + j)))
      linarith

/-! ## Demand environments (copied from adjusted_target_lower_bound) -/

lemma mpe_D_meas {μ : Measure ℝ} (S : DemandEnv μ) (t : ℕ) : Measurable (S.D t) :=
  (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl

/-- The demands of an environment are almost surely nonnegative. -/
lemma mpe_demand_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  have h1 : S.P (S.D t ⁻¹' Set.Iio 0) = 0 := by
    have := Measure.map_apply (μ := S.P) (mpe_D_meas S t) (measurableSet_Iio (a := (0 : ℝ)))
    rw [S.law t, hμ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1

/-- `μ(D < z*) ≤ p / (p + h)`. -/
lemma mpe_Iio_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) :
    (μ (Set.Iio (nvTarget μ h p))).toReal ≤ p / (p + h) := by
  have hlow : ∀ y, y < nvTarget μ h p → μ (Set.Iic y) ≤ ENNReal.ofReal (p / (p + h)) := by
    intro y hy
    rcases lt_or_ge y 0 with hy0 | hy0
    · calc μ (Set.Iic y) ≤ μ (Set.Iio 0) := measure_mono (Set.Iic_subset_Iio.2 hy0)
        _ = 0 := hμ
        _ ≤ _ := zero_le
    · rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Iic y))]
      apply ENNReal.ofReal_le_ofReal
      by_contra hcon
      have hmem : y ∈ {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal} :=
        ⟨hy0, (not_le.1 hcon).le⟩
      have hzy : nvTarget μ h p ≤ y := csInf_le ⟨0, fun a ha => ha.1⟩ hmem
      linarith
  have hIio : μ (Set.Iio (nvTarget μ h p)) ≤ ENNReal.ofReal (p / (p + h)) := by
    have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have hU : Set.Iio (nvTarget μ h p)
        = ⋃ n : ℕ, Set.Iic (nvTarget μ h p - 1 / ((n : ℝ) + 1)) := by
      ext y
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        linarith [hpos n]
    have hmono : Monotone (fun n : ℕ => Set.Iic (nvTarget μ h p - 1 / ((n : ℝ) + 1))) := by
      intro a b hab
      apply Set.Iic_subset_Iic.2
      have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by
        have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        linarith
      have : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hab'
      linarith
    rw [hU, hmono.measure_iUnion]
    exact iSup_le fun n => hlow _ (by linarith [hpos n])
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hp.le (by linarith)) hIio

/-- Boxes of consecutive demands: measurability and product formula. -/
theorem mpe_box {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (A : ℕ → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    MeasurableSet[F n] {ω | ∀ i < n, D i ω ∈ A i} ∧
      P {ω | ∀ i < n, D i ω ∈ A i} = ∏ i ∈ Finset.range n, μ (A i) := by
  induction n with
  | zero =>
    have e : {ω : Ω | ∀ i < 0, D i ω ∈ A i} = Set.univ := by
      ext ω; simp
    rw [e]
    exact ⟨MeasurableSet.univ, by simp⟩
  | succ n ih =>
    have hset : {ω | ∀ i < n + 1, D i ω ∈ A i} = D n ⁻¹' A n ∩ {ω | ∀ i < n, D i ω ∈ A i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hω
        exact ⟨hω n (by omega), fun i hi => hω i (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h2 i hi
        · exact h1
    rw [hset]
    refine ⟨(hDF n (hA n)).inter (hFmono (Nat.le_succ n) _ ih.1), ?_⟩
    have hDm : Measurable (D n) := (hDF n).mono (hFle (n + 1)) le_rfl
    have hc : MeasurableSet[MeasurableSpace.comap (D n) inferInstance] (D n ⁻¹' A n) :=
      ⟨A n, hA n, rfl⟩
    rw [(Indep_iff _ _ _).1 (hind n) _ _ hc ih.1, ih.2, Finset.prod_range_succ,
      ← Measure.map_apply hDm (hA n), hlaw n, mul_comm]

/-- The first `L` demands have law `μ^L`. -/
theorem mpe_law_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (L : ℕ) :
    P.map (fun ω (i : Fin L) => D i ω) = Measure.pi (fun _ : Fin L => μ) := by
  have hDm : ∀ n, Measurable (D n) := fun n => (hDF n).mono (hFle (n + 1)) le_rfl
  have hV : Measurable (fun ω (i : Fin L) => D i ω) := measurable_pi_lambda _ (fun i => hDm i)
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  rw [Measure.map_apply hV (MeasurableSet.univ_pi hs)]
  set A : ℕ → Set ℝ := fun i => if h : i < L then s ⟨i, h⟩ else Set.univ with hA_def
  have hA : ∀ i, MeasurableSet (A i) := fun i => by
    simp only [hA_def]
    split_ifs with h
    · exact hs _
    · exact MeasurableSet.univ
  have hpre : (fun ω (i : Fin L) => D i ω) ⁻¹' Set.univ.pi s = {ω | ∀ i < L, D i ω ∈ A i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, hA_def]
    constructor
    · intro hω i hi
      rw [dif_pos hi]
      exact hω ⟨i, hi⟩
    · intro hω i
      have := hω i i.isLt
      rwa [dif_pos i.isLt] at this
  rw [hpre, (mpe_box P μ F hFmono D hDF hFle hind hlaw A hA L).2,
    ← Fin.prod_univ_eq_prod_range (fun i => μ (A i)) L]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [hA_def, dif_pos i.isLt]

/-- The demands `D_k, ..., D_{k+L-1}` have law `μ^L` in every environment. -/
lemma mpe_law_block {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k L : ℕ) :
    S.P.map (fun ω (j : Fin L) => S.D (k + j) ω) = Measure.pi (fun _ : Fin L => μ) :=
  mpe_law_pi S.P μ (fun n => S.𝓕 (k + n)) (fun a b hab => S.𝓕.mono (by omega))
    (fun n => S.D (k + n)) (fun n => (S.meas (k + n)).mono (S.𝓕.mono (by omega)) le_rfl)
    (fun n => S.𝓕.le _) (fun n => S.indep (k + n)) (fun n => S.law (k + n)) L

/-- `P(D_k, ..., D_{k+r-1} < z) = μ(D < z)^r`. -/
lemma mpe_box_low {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k r : ℕ)
    (z : ℝ) : S.P {ω | ∀ j < r, S.D (k + j) ω < z} = μ (Set.Iio z) ^ r := by
  have := (mpe_box S.P μ (fun n => S.𝓕 (k + n)) (fun a b hab => S.𝓕.mono (by omega))
    (fun n => S.D (k + n)) (fun n => (S.meas (k + n)).mono (S.𝓕.mono (by omega)) le_rfl)
    (fun n => S.𝓕.le _) (fun n => S.indep (k + n)) (fun n => S.law (k + n))
    (fun _ => Set.Iio z) (fun _ => measurableSet_Iio) r).2
  simpa [Finset.prod_const, Finset.card_range] using this

/-- `{D_k < z, …, D_{k+M-1} < z} ∈ 𝓕_{k+M}`. -/
theorem mpe_A_meas {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (k M : ℕ) :
    MeasurableSet[S.𝓕 (k + M)] {ω | ∀ i < M, S.D (k + i) ω < z} := by
  have hset : {ω | ∀ i < M, S.D (k + i) ω < z} =
      ⋂ i ∈ Finset.range M, S.D (k + i) ⁻¹' Set.Iio z := by
    ext ω; simp
  rw [hset]
  refine Finset.measurableSet_biInter _ (fun i hi => ?_)
  have hi' : i < M := Finset.mem_range.1 hi
  exact S.𝓕.mono (by omega) _ ((S.meas (k + i)) measurableSet_Iio)

/-- If `A ⊥ B` and `C ⊥ (A ⊔ B)`, then `(C ⊔ A) ⊥ B`. -/
theorem mpe_indep_sup {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (A B C : MeasurableSpace Ω) (hA : A ≤ mΩ) (hB : B ≤ mΩ)
    (hC : C ≤ mΩ) (hAB : Indep A B P) (hCAB : Indep C (A ⊔ B) P) : Indep (C ⊔ A) B P := by
  set p1 : Set (Set Ω) :=
    {u | ∃ a c, MeasurableSet[A] a ∧ MeasurableSet[C] c ∧ u = a ∩ c} with hp1_def
  have hp1 : IsPiSystem p1 := by
    rintro _ ⟨a1, c1, ha1, hc1, rfl⟩ _ ⟨a2, c2, ha2, hc2, rfl⟩ _
    refine ⟨a1 ∩ a2, c1 ∩ c2, ha1.inter ha2, hc1.inter hc2, ?_⟩
    ext x; simp only [Set.mem_inter_iff]; tauto
  have hgen : C ⊔ A = MeasurableSpace.generateFrom p1 := by
    apply le_antisymm
    · refine sup_le (fun c hc => ?_) (fun a ha => ?_)
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, c, MeasurableSet.univ, hc, (Set.univ_inter c).symm⟩
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨a, Set.univ, ha, MeasurableSet.univ, (Set.inter_univ a).symm⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨a, c, ha, hc, rfl⟩
      exact MeasurableSet.inter ((le_sup_right : A ≤ C ⊔ A) a ha)
        ((le_sup_left : C ≤ C ⊔ A) c hc)
  refine IndepSets.indep (sup_le hC hA) hB hp1 (@MeasurableSpace.isPiSystem_measurableSet Ω B)
    hgen (@MeasurableSpace.generateFrom_measurableSet Ω B).symm ?_
  rw [IndepSets_iff]
  rintro _ b ⟨a, c, ha, hc, rfl⟩ hb
  have hab : MeasurableSet[A ⊔ B] (a ∩ b) :=
    MeasurableSet.inter ((le_sup_left : A ≤ A ⊔ B) a ha) ((le_sup_right : B ≤ A ⊔ B) b hb)
  have h1 := (Indep_iff _ _ _).1 hCAB c (a ∩ b) hc hab
  have h2 := (Indep_iff _ _ _).1 hCAB c a hc ((le_sup_left : A ≤ A ⊔ B) a ha)
  have h3 := (Indep_iff _ _ _).1 hAB a b ha hb
  calc P (a ∩ c ∩ b) = P (c ∩ (a ∩ b)) := by
        congr 1; ext x; simp only [Set.mem_inter_iff]; tauto
    _ = P c * P (a ∩ b) := h1
    _ = P c * (P a * P b) := by rw [h3]
    _ = P (c ∩ a) * P b := by rw [h2, mul_assoc]
    _ = P (a ∩ c) * P b := by rw [Set.inter_comm]

/-- The σ-algebra of the demands `D_k, ..., D_{k+n-1}`. -/
@[instance_reducible]
noncomputable def mpeSig {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) : MeasurableSpace S.Ω :=
  ⨆ i ∈ Finset.range n, MeasurableSpace.comap (S.D (k + i)) inferInstance

lemma mpeSig_meas {μ : Measure ℝ} (S : DemandEnv μ) (k n i : ℕ) (hi : i < n) :
    Measurable[mpeSig S k n] (S.D (k + i)) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Finset.range n) =>
    MeasurableSpace.comap (S.D (k + j)) inferInstance) i (Finset.mem_range.2 hi))

lemma mpeSig_le_F {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) : mpeSig S k n ≤ S.𝓕 (k + n) := by
  refine iSup₂_le (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  exact (S.meas _).comap_le.trans (S.𝓕.mono (by omega))

lemma mpeSig_le {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) : mpeSig S k n ≤ S.mΩ :=
  (mpeSig_le_F S k n).trans (S.𝓕.le _)

/-- Future demands are independent of the past: `σ(D_k, ..., D_{k+n-1}) ⊥ 𝓕_k`. -/
lemma mpeSig_indep {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) :
    Indep (mpeSig S k n) (S.𝓕 k) S.P := by
  induction n with
  | zero =>
    have e : mpeSig S k 0 = ⊥ := by simp [mpeSig]
    rw [e]; exact indep_bot_left _
  | succ n ih =>
    have e : mpeSig S k (n + 1) =
        MeasurableSpace.comap (S.D (k + n)) inferInstance ⊔ mpeSig S k n := by
      simp only [mpeSig, Finset.range_add_one, Finset.iSup_insert]
    rw [e]
    have hB : S.𝓕 k ≤ S.𝓕 (k + n) := S.𝓕.mono (by omega)
    refine mpe_indep_sup _ _ _ (mpeSig_le S k n) (S.𝓕.le _) (mpe_D_meas S _).comap_le ih ?_
    exact indep_of_indep_of_le_right (S.indep _) (sup_le (mpeSig_le_F S k n) hB)


/-! ## Clearing lengths (copied from marks_procedure_draws) -/

/-- A clearing cycle has length `0` exactly when no draw from `k` on reaches `z`. -/
theorem mpe_CL_eq_zero_iff (ξ : ℕ → ℝ) (z : ℝ) (k : ℕ) :
    clearingLength ξ z k = 0 ↔ ∀ i, ξ (k + i) < z := by
  unfold clearingLength
  rw [Nat.sInf_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h.1 (by norm_num)
    · intro i
      by_contra hc
      have hmem : i + 1 ∈ {N : ℕ | 1 ≤ N ∧ z ≤ ξ (k + N - 1)} :=
        ⟨by omega, by rw [show k + (i + 1) - 1 = k + i by omega]; exact not_lt.1 hc⟩
      rw [h] at hmem
      exact hmem
  · intro h
    right
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hN
    have := h (N - 1)
    rwa [show k + (N - 1) = k + N - 1 by omega] at this

/-- A clearing cycle has length `M + 1` exactly when draw `k + M` is the first one from `k` on
that reaches `z`. -/
theorem mpe_CL_eq_succ_iff (ξ : ℕ → ℝ) (z : ℝ) (k M : ℕ) :
    clearingLength ξ z k = M + 1 ↔ z ≤ ξ (k + M) ∧ ∀ i < M, ξ (k + i) < z := by
  unfold clearingLength
  constructor
  · intro h
    have hne : {N : ℕ | 1 ≤ N ∧ z ≤ ξ (k + N - 1)}.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Nat.sInf_empty] at h
      omega
    have hmem := Nat.sInf_mem hne
    rw [h] at hmem
    refine ⟨by simpa using hmem.2, fun i hi => ?_⟩
    have hnot : i + 1 ∉ {N : ℕ | 1 ≤ N ∧ z ≤ ξ (k + N - 1)} :=
      Nat.notMem_of_lt_sInf (by omega)
    by_contra hc
    exact hnot ⟨by omega, by rw [show k + (i + 1) - 1 = k + i by omega]; exact not_lt.1 hc⟩
  · rintro ⟨h1, h2⟩
    have hmem : M + 1 ∈ {N : ℕ | 1 ≤ N ∧ z ≤ ξ (k + N - 1)} := ⟨by omega, by simpa using h1⟩
    apply le_antisymm (Nat.sInf_le hmem)
    apply le_csInf ⟨_, hmem⟩
    intro N hN
    by_contra hc
    have hN1 : 1 ≤ N := hN.1
    have h3 := hN.2
    rw [show k + N - 1 = k + (N - 1) by omega] at h3
    have := h2 (N - 1) (by omega)
    linarith

/-- Before the end of a clearing cycle every draw is below `z`. -/
theorem mpe_lt_CL (ξ : ℕ → ℝ) (z : ℝ) (k M : ℕ) (hM : M < clearingLength ξ z k) :
    ∀ i < M, ξ (k + i) < z := by
  have hne : clearingLength ξ z k ≠ 0 := by omega
  obtain ⟨L, hL⟩ : ∃ L, clearingLength ξ z k = L + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_ne_zero hne).symm⟩
  have := ((mpe_CL_eq_succ_iff ξ z k L).1 hL).2
  intro i hi
  exact this i (by omega)


/-! ## The slope estimate on the space of draw sequences -/

/-- `P_n` only depends on the first `n` demands. -/
theorem mpe_packing_congr (m n : ℕ) (d d' y : ℕ → ℝ) (hd : ∀ k < n, d k = d' k) :
    packing m n d y = packing m n d' y := by
  have hW : ∀ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m d y i = ∑ i ∈ J, windowSurplus m d' y i := by
    intro J hJ
    refine Finset.sum_congr rfl (fun i hi => ?_)
    unfold windowSurplus
    congr 1
    refine Finset.sum_congr rfl (fun j hj => hd _ ?_)
    have h1 := hJ.1 i hi
    have h2 := Finset.mem_range.1 hj
    omega
  unfold packing
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, hW J hJ⟩
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, (hW J hJ).symm⟩

theorem mpe_packing_meas2 {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (hm : 1 ≤ m)
    (D : ℕ → Ω → ℝ) (S : Ω → ℝ) (hS : Measurable S) (n : ℕ) (hD : ∀ k < n, Measurable (D k)) :
    Measurable (fun ω => packing m n (fun k => D k ω) (fun _ => S ω)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hn | hn
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => S ω)) = fun _ => 0 := by
        funext ω; exact (packing_recursion m hm _).1 _ n hn
      rw [e]; exact measurable_const
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => S ω)) = fun ω =>
          max (packing m (n - 1) (fun k => D k ω) (fun _ => S ω))
            (packing m (n - m) (fun k => D k ω) (fun _ => S ω) +
              (S ω - ∑ j ∈ Finset.range m, D (n - m + j) ω)) := by
        funext ω; rw [(packing_recursion m hm _).2.1 _ n hn]; rfl
      rw [e]
      refine (ih _ (by omega) (fun k hk => hD k (by omega))).max
        ((ih _ (by omega) (fun k hk => hD k (by omega))).add
          (hS.sub (Finset.measurable_sum _ (fun j hj => hD _ ?_))))
      rw [Finset.mem_range] at hj
      omega

theorem mpe_RFE_meas (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    Measurable (fun q : (ℕ → ℝ) × ℝ => reversedFirstExpiry m n q.1 q.2) := by
  have h1 : Measurable (fun q : (ℕ → ℝ) × ℝ => packing m n (fun k => q.1 k) (fun _ => q.2)) :=
    mpe_packing_meas2 m hm (fun k (q : (ℕ → ℝ) × ℝ) => q.1 k) (fun q => q.2) measurable_snd n
      (fun k _ => (measurable_pi_apply k).comp measurable_fst)
  have h2 : Measurable (fun q : (ℕ → ℝ) × ℝ =>
      packing m (n - 1) (fun k => q.1 (k + 1)) (fun _ => q.2)) :=
    mpe_packing_meas2 m hm (fun k (q : (ℕ → ℝ) × ℝ) => q.1 (k + 1)) (fun q => q.2)
      measurable_snd (n - 1) (fun k _ => (measurable_pi_apply (k + 1)).comp measurable_fst)
  exact h1.sub h2

/-- The length of the clearing cycle at the start of a sequence is measurable. -/
theorem mpe_N_meas (z : ℝ) : Measurable (fun x : ℕ → ℝ => clearingLength x z 0) := by
  refine measurable_to_countable' (fun N => ?_)
  cases N with
  | zero =>
    have hset : (fun x : ℕ → ℝ => clearingLength x z 0) ⁻¹' {0} =
        ⋂ i, {x : ℕ → ℝ | x i < z} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [mpe_CL_eq_zero_iff]
      simp
    rw [hset]
    exact MeasurableSet.iInter (fun i => measurableSet_lt (measurable_pi_apply i) measurable_const)
  | succ M =>
    have hset : (fun x : ℕ → ℝ => clearingLength x z 0) ⁻¹' {M + 1} =
        {x : ℕ → ℝ | z ≤ x M} ∩ ⋂ i ∈ Finset.range M, {x : ℕ → ℝ | x i < z} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, Finset.mem_range]
      rw [mpe_CL_eq_succ_iff]
      simp
    rw [hset]
    exact (measurableSet_le measurable_const (measurable_pi_apply M)).inter
      (Finset.measurableSet_biInter _
        (fun i _ => measurableSet_lt (measurable_pi_apply i) measurable_const))

theorem mpe_seq_lim_left (f : ℝ → ℝ) (s c : ℝ) (h : ∀ᶠ σ in 𝓝[≤] s, f σ = f s + c * (σ - s)) :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) * (f s - f (s - 1 / ((j : ℝ) + 1)))) atTop (𝓝 c) := by
  have ht : Tendsto (fun j : ℕ => s - 1 / ((j : ℝ) + 1)) atTop (𝓝[≤] s) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub s
      simpa using this
    · exact Eventually.of_forall (fun j => by
        have : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
        simp only [Set.mem_Iic]; linarith)
  have hev := ht.eventually h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with j hj
  rw [hj]
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Marks are jointly measurable in the sequence and the level, for a measurable length. -/
theorem mpe_mark_meas (m : ℕ) (hm : 1 ≤ m) (z : ℝ) (nf : (ℕ → ℝ) → ℕ) (hnf : Measurable nf) :
    Measurable (fun q : (ℕ → ℝ) × ℝ => reversedFirstMark m (nf q.1) q.1 q.2 z) := by
  have h1 : Measurable (fun r : ℕ × ((ℕ → ℝ) × ℝ) => reversedFirstExpiry m r.1 r.2.1 r.2.2) :=
    measurable_from_prod_countable_right (fun n => mpe_RFE_meas m hm n)
  have hF : ∀ {α : Type} [MeasurableSpace α] (a : α → (ℕ → ℝ)) (b : α → ℝ), Measurable a →
      Measurable b → Measurable (fun t => reversedFirstExpiry m (nf (a t)) (a t) (b t)) :=
    fun a b ha hb => h1.comp ((hnf.comp ha).prodMk (ha.prodMk hb))
  have hR : Measurable (fun q : (ℕ → ℝ) × ℝ =>
      derivWithin (reversedFirstExpiry m (nf q.1) q.1) (Set.Ici q.2) q.2) := by
    refine measurable_of_tendsto_metrizable (f := fun (j : ℕ) (q : (ℕ → ℝ) × ℝ) =>
      ((j : ℝ) + 1) * (reversedFirstExpiry m (nf q.1) q.1 (q.2 + 1 / ((j : ℝ) + 1)) -
        reversedFirstExpiry m (nf q.1) q.1 q.2)) (fun j => ?_) ?_
    · exact measurable_const.mul ((hF _ _ measurable_fst (measurable_snd.add_const _)).sub
        (hF _ _ measurable_fst measurable_snd))
    · rw [tendsto_pi_nhds]
      intro q
      have := (mpe_mark_facts m hm (nf q.1) q.1 q.2).2
      have e : reversedFirstMark m (nf q.1) q.1 q.2 (q.2 + 1) =
          derivWithin (reversedFirstExpiry m (nf q.1) q.1) (Set.Ici q.2) q.2 := by
        unfold reversedFirstMark; rw [if_pos (lt_add_one _)]
      rw [e] at this
      exact mpe_seq_lim _ q.2 _ this
  have hL : Measurable (fun q : (ℕ → ℝ) × ℝ =>
      derivWithin (reversedFirstExpiry m (nf q.1) q.1) (Set.Iic q.2) q.2) := by
    refine measurable_of_tendsto_metrizable (f := fun (j : ℕ) (q : (ℕ → ℝ) × ℝ) =>
      ((j : ℝ) + 1) * (reversedFirstExpiry m (nf q.1) q.1 q.2 -
        reversedFirstExpiry m (nf q.1) q.1 (q.2 - 1 / ((j : ℝ) + 1)))) (fun j => ?_) ?_
    · exact measurable_const.mul ((hF _ _ measurable_fst measurable_snd).sub
        (hF _ _ measurable_fst (measurable_snd.sub_const _)))
    · rw [tendsto_pi_nhds]
      intro q
      exact mpe_seq_lim_left _ q.2 _ (mpe_mark_facts_left m hm (nf q.1) q.1 q.2).2
  have e : (fun q : (ℕ → ℝ) × ℝ => reversedFirstMark m (nf q.1) q.1 q.2 z) = fun q =>
      if q.2 < z then derivWithin (reversedFirstExpiry m (nf q.1) q.1) (Set.Ici q.2) q.2
      else derivWithin (reversedFirstExpiry m (nf q.1) q.1) (Set.Iic q.2) q.2 := by
    funext q; rfl
  rw [e]
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_const) hR hL

/-- The slope estimate of an iteration that starts at the beginning of the sequence `x`. -/
noncomputable def mpeG (m : ℕ) (h p w z : ℝ) (x : ℕ → ℝ) (y : ℝ) : ℝ :=
  markStep m h p w z x 0 y

theorem mpe_G_eq (m : ℕ) (h p w z : ℝ) (x : ℕ → ℝ) (y : ℝ) :
    mpeG m h p w z x y = (p + h) * (if y < z then (if x 0 ≤ y then 1 else 0)
      else (if x 0 < y then 1 else 0)) - p +
        w * reversedFirstMark m (clearingLength x z 0) x y z := by
  unfold mpeG markStep
  simp only [zero_add]

theorem mpe_CL_shift (ξ : ℕ → ℝ) (z : ℝ) (k : ℕ) :
    clearingLength (fun i => ξ (k + i)) z 0 = clearingLength ξ z k := by
  unfold clearingLength
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [show k + (0 + N - 1) = k + N - 1 by omega] at h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [show k + (0 + N - 1) = k + N - 1 by omega]⟩

theorem mpe_step_shift (m : ℕ) (h p w z : ℝ) (ξ : ℕ → ℝ) (k : ℕ) (s : ℝ) :
    markStep m h p w z ξ k s = mpeG m h p w z (fun i => ξ (k + i)) s := by
  rw [mpe_G_eq, mpe_CL_shift]
  unfold markStep
  simp only [add_zero]

theorem mpe_G_meas (m : ℕ) (hm : 1 ≤ m) (h p w z : ℝ) :
    Measurable (fun q : (ℕ → ℝ) × ℝ => mpeG m h p w z q.1 q.2) := by
  simp only [mpe_G_eq]
  have hM := mpe_mark_meas m hm z (fun x => clearingLength x z 0) (mpe_N_meas z)
  have hI : Measurable (fun q : (ℕ → ℝ) × ℝ => if q.2 < z then (if q.1 0 ≤ q.2 then (1 : ℝ) else 0)
      else (if q.1 0 < q.2 then (1 : ℝ) else 0)) := by
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_const) ?_ ?_
    · exact Measurable.ite (measurableSet_le ((measurable_pi_apply 0).comp measurable_fst)
        measurable_snd) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_lt ((measurable_pi_apply 0).comp measurable_fst)
        measurable_snd) measurable_const measurable_const
  exact ((measurable_const.mul hI).sub measurable_const).add (measurable_const.mul hM)

theorem mpe_G_bound (m : ℕ) (hm : 1 ≤ m) (h p w z : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w)
    (x : ℕ → ℝ) (y : ℝ) : |mpeG m h p w z x y| ≤ markBound h p w := by
  rw [mpe_G_eq]
  have hM := mpe_mark01 m hm (clearingLength x z 0) x y z
  have k1 := le_max_left p (h + w)
  have k2 := le_max_right p (h + w)
  unfold markBound
  rcases hM with hM | hM <;> rw [hM] <;> split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- The slope estimate only depends on the draws of its clearing cycle. -/
theorem mpe_G_trunc (m : ℕ) (h p w z : ℝ) (x : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N)
    (hxN : clearingLength x z 0 = N) (y : ℝ) :
    mpeG m h p w z (fun i => if i < N then x i else 0) y = mpeG m h p w z x y := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hN' : clearingLength (fun i => if i < M + 1 then x i else 0) z 0 = M + 1 := by
    rw [mpe_CL_eq_succ_iff] at hxN ⊢
    simp only [zero_add] at hxN ⊢
    refine ⟨?_, fun i hi => ?_⟩
    · rw [if_pos (show M < M + 1 by omega)]; exact hxN.1
    · rw [if_pos (show i < M + 1 by omega)]; exact hxN.2 i hi
  have hR : reversedFirstExpiry m (M + 1) (fun i => if i < M + 1 then x i else 0) =
      reversedFirstExpiry m (M + 1) x := by
    funext σ
    unfold reversedFirstExpiry
    rw [mpe_packing_congr m (M + 1) _ x _ (fun k hk => by rw [if_pos hk]),
      mpe_packing_congr m (M + 1 - 1) (fun i => if i + 1 < M + 1 then x (i + 1) else 0)
        (fun i => x (i + 1)) _ (fun k hk => by rw [if_pos (by omega)])]
  rw [mpe_G_eq, mpe_G_eq, hN', hxN]
  unfold reversedFirstMark
  rw [hR, if_pos (show 0 < M + 1 by omega)]

/-! ## The future draws: law, independence, freezing -/

section env
variable {μ : Measure ℝ} (S : DemandEnv μ)

/-- The draws from `k` on form an i.i.d. sequence with law `μ`. -/
theorem mpe_law_shift [IsProbabilityMeasure μ] (k : ℕ) :
    S.P.map (fun ω i => S.D (k + i) ω) = Measure.infinitePi (fun _ : ℕ => μ) := by
  apply Measure.eq_infinitePi
  intro s t ht
  have hX : Measurable (fun ω i => S.D (k + i) ω) :=
    measurable_pi_lambda _ (fun i => mpe_D_meas S (k + i))
  rw [Measure.map_apply hX (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  set L := s.sup id + 1 with hL
  have hsL : ∀ i ∈ s, i < L := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  set A : ℕ → Set ℝ := fun i => if i ∈ s then t i else Set.univ with hA_def
  have hA : ∀ i, MeasurableSet (A i) := fun i => by
    simp only [hA_def]; split_ifs
    · exact ht i
    · exact MeasurableSet.univ
  have hpre : (fun ω i => S.D (k + i) ω) ⁻¹' Set.pi (↑s) t =
      {ω | ∀ i < L, S.D (k + i) ω ∈ A i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_ofPred_eq, hA_def]
    constructor
    · intro hω i _
      split_ifs with his
      · exact hω i his
      · trivial
    · intro hω i his
      have := hω i (hsL i his)
      rwa [if_pos his] at this
  rw [hpre, (mpe_box S.P μ (fun n => S.𝓕 (k + n)) (fun a b hab => S.𝓕.mono (by omega))
    (fun n => S.D (k + n)) (fun n => (S.meas (k + n)).mono (S.𝓕.mono (by omega)) le_rfl)
    (fun n => S.𝓕.le _) (fun n => S.indep (k + n)) (fun n => S.law (k + n)) A hA L).2]
  have e : ∀ i ∈ Finset.range L, μ (A i) = if i ∈ s then μ (t i) else 1 := by
    intro i _
    simp only [hA_def]
    split_ifs <;> simp
  rw [Finset.prod_congr rfl e, Finset.prod_ite_mem, Finset.inter_eq_right.2]
  intro i hi
  exact Finset.mem_range.2 (hsL i hi)

/-- The draws from `k` on are independent of `𝓕_k`. -/
theorem mpe_indep_future (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω i => S.D (k + i) ω) MeasurableSpace.pi) (S.𝓕 k) S.P := by
  have hmono : Monotone (fun n => mpeSig S k n) := by
    intro a b hab
    refine iSup₂_le (fun i hi => ?_)
    exact (mpeSig_meas S k b i (by rw [Finset.mem_range] at hi; omega)).comap_le
  have hsup : Indep (⨆ n, mpeSig S k n) (S.𝓕 k) S.P :=
    indep_iSup_of_directed_le (fun n => mpeSig_indep S k n) (fun n => mpeSig_le S k n)
      (S.𝓕.le k) hmono.directed_le
  refine indep_of_indep_of_le_left hsup ?_
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le (fun i => ?_)
  exact ((mpeSig_meas S k (i + 1) i (by omega)).comap_le).trans
    (le_iSup (fun n => mpeSig S k n) (i + 1))

end env

/-- Freezing an independent sequence: `E F(V, X) = E ∫ F(V, x) dν(x)` when `X ⊥ V` has law `ν`. -/
theorem mpe_freeze {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {β : Type*} [MeasurableSpace β] {V : Ω → β} {X : Ω → (ℕ → ℝ)} (hV : Measurable V)
    (hX : Measurable X) (hind : IndepFun V X P) (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν]
    (hlaw : P.map X = ν) (F : β × (ℕ → ℝ) → ℝ) (hF : Measurable F) (C : ℝ)
    (hC : ∀ q, |F q| ≤ C) :
    ∫ ω, F (V ω, X ω) ∂P = ∫ ω, (∫ x, F (V ω, x) ∂ν) ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hX.aemeasurable).1 hind
  rw [hlaw] at hmap
  haveI := Measure.isProbabilityMeasure_map (μ := P) hV.aemeasurable
  have hFi : Integrable F ((P.map V).prod ν) :=
    Integrable.of_bound hF.aestronglyMeasurable C
      (ae_of_all _ (fun q => by rw [Real.norm_eq_abs]; exact hC q))
  calc ∫ ω, F (V ω, X ω) ∂P = ∫ q, F q ∂(P.map (fun ω => (V ω, X ω))) :=
        (integral_map (hV.prodMk hX).aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ q, F q ∂((P.map V).prod ν) := by rw [hmap]
    _ = ∫ v, ∫ x, F (v, x) ∂ν ∂(P.map V) := integral_prod _ hFi
    _ = ∫ ω, ∫ x, F (V ω, x) ∂ν ∂P :=
        integral_map hV.aemeasurable
          (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable

section cond
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ)

/-- Conditioning on the past at a fixed position `k`: the slope estimate on the future draws
averages to its mean at the current level. -/
theorem mpe_cond (k : ℕ) (B : Set S.Ω) (hB : MeasurableSet[S.𝓕 k] B) (Y : S.Ω → ℝ)
    (hY : Measurable[S.𝓕 k] Y) (lo hi a : ℝ) (hYb : ∀ ω, Y ω ∈ Set.Icc lo hi)
    (Gf : (ℕ → ℝ) → ℝ → ℝ) (hG : Measurable (fun q : (ℕ → ℝ) × ℝ => Gf q.1 q.2)) (Hb : ℝ)
    (hGb : ∀ x y, |Gf x y| ≤ Hb) :
    ∫ ω in B, Gf (fun i => S.D (k + i) ω) (Y ω) * (Y ω - a) ∂S.P =
      ∫ ω in B, (∫ x, Gf x (Y ω) ∂(Measure.infinitePi (fun _ : ℕ => μ))) * (Y ω - a) ∂S.P := by
  set ν := Measure.infinitePi (fun _ : ℕ => μ) with hν
  set X : S.Ω → (ℕ → ℝ) := fun ω i => S.D (k + i) ω with hXdef
  have hXm : Measurable X := measurable_pi_lambda _ (fun i => mpe_D_meas S (k + i))
  have hBm : MeasurableSet B := S.𝓕.le k _ hB
  set cl : ℝ → ℝ := fun y => max lo (min hi y) with hcl
  have hclm : Measurable cl := measurable_const.max (measurable_const.min measurable_id)
  have hclY : ∀ ω, cl (Y ω) = Y ω := fun ω => by
    simp only [hcl]; rw [min_eq_right (hYb ω).2, max_eq_right (hYb ω).1]
  set V : S.Ω → ℝ × ℝ := fun ω => (B.indicator (fun _ => (1 : ℝ)) ω, Y ω) with hV
  have hVF : Measurable[S.𝓕 k] V := (measurable_const.indicator hB).prodMk hY
  have hVm : Measurable V := hVF.mono (S.𝓕.le k) le_rfl
  have hind : IndepFun V X S.P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (mpe_indep_future S k).symm hVF.comap_le
  set F : (ℝ × ℝ) × (ℕ → ℝ) → ℝ :=
    fun q => max 0 (min 1 q.1.1) * (Gf q.2 (cl q.1.2) * (cl q.1.2 - a)) with hF
  have hFm : Measurable F := by
    refine (measurable_const.max (measurable_const.min
      (measurable_fst.comp measurable_fst))).mul (Measurable.mul ?_ ?_)
    · exact hG.comp (measurable_snd.prodMk (hclm.comp (measurable_snd.comp measurable_fst)))
    · exact (hclm.comp (measurable_snd.comp measurable_fst)).sub measurable_const
  have hclb : ∀ y, |cl y - a| ≤ |lo - a| + |hi - a| := by
    intro y
    simp only [hcl]
    rw [abs_le]
    constructor
    · have h1 := le_max_left lo (min hi y)
      have h2 := neg_abs_le (lo - a)
      have h3 := abs_nonneg (hi - a)
      linarith
    · rcases le_total lo (min hi y) with hh | hh
      · rw [max_eq_right hh]
        have h1 := min_le_left hi y
        have h2 := le_abs_self (hi - a)
        have h3 := abs_nonneg (lo - a)
        linarith
      · rw [max_eq_left hh]
        have h2 := le_abs_self (lo - a)
        have h3 := abs_nonneg (hi - a)
        linarith
  have hFb : ∀ q, |F q| ≤ 1 * (Hb * (|lo - a| + |hi - a|)) := by
    intro q
    simp only [hF]
    rw [abs_mul, abs_mul]
    have h1 : |max 0 (min 1 q.1.1)| ≤ 1 := by
      rw [abs_le]; constructor
      · linarith [le_max_left 0 (min 1 q.1.1)]
      · exact max_le (by norm_num) (min_le_left _ _)
    have h2 := hGb q.2 (cl q.1.2)
    have h3 := hclb q.1.2
    have h4 : 0 ≤ Hb := (abs_nonneg _).trans (hGb q.2 0)
    gcongr
  have hfr := mpe_freeze hVm hXm hind ν (mpe_law_shift S k) F hFm _ hFb
  have hL : ∫ ω in B, Gf (fun i => S.D (k + i) ω) (Y ω) * (Y ω - a) ∂S.P =
      ∫ ω, F (V ω, X ω) ∂S.P := by
    rw [← integral_indicator hBm]
    congr 1
    funext ω
    by_cases hω : ω ∈ B
    · simp only [Set.indicator_of_mem hω, hF, hV, hclY]
      rw [show max (0 : ℝ) (min 1 1) = 1 by norm_num, one_mul]
    · simp only [Set.indicator_of_notMem hω, hF, hV]
      rw [show max (0 : ℝ) (min 1 0) = 0 by norm_num, zero_mul]
  have hR : ∫ ω in B, (∫ x, Gf x (Y ω) ∂ν) * (Y ω - a) ∂S.P =
      ∫ ω, (∫ x, F (V ω, x) ∂ν) ∂S.P := by
    rw [← integral_indicator hBm]
    congr 1
    funext ω
    by_cases hω : ω ∈ B
    · simp only [Set.indicator_of_mem hω, hF, hV, hclY]
      rw [show max (0 : ℝ) (min 1 1) = 1 by norm_num]
      simp only [one_mul]
      rw [integral_mul_const]
    · simp only [Set.indicator_of_notMem hω, hF, hV]
      rw [show max (0 : ℝ) (min 1 0) = 0 by norm_num]
      simp only [zero_mul, integral_zero]
  rw [hL, hR, hfr]

end cond

/-! ## Packing bounds (copied from reversed_store_expectations) -/


/-- Pathwise, `|P_n(s) - P_n(t)| ≤ n |s - t|` (from `one_level_guarantee_root`). -/
theorem mpe_packing_lip (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s t : ℝ) (n : ℕ) :
    |packing m n d (fun _ => s) - packing m n d (fun _ => t)| ≤ n * |s - t| := by
  obtain ⟨h0, h1, -⟩ := packing_recursion m hm d
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hn | hn
    · rw [h0 _ n hn, h0 _ n hn, sub_self, abs_zero]; positivity
    · rw [h1 _ n hn, h1 _ n hn]
      have ha := ih (n - 1) (by omega)
      have hb := ih (n - m) (by omega)
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hc1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have hc2 : ((n - m : ℕ) : ℝ) + 1 ≤ n := by rw [Nat.cast_sub hn]; linarith
      have habs := abs_nonneg (s - t)
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · nlinarith
      · simp only [windowSurplus]
        rw [abs_le] at hb ⊢
        have h3 := neg_abs_le (s - t)
        have h4 := le_abs_self (s - t)
        have h5 : ((n - m : ℕ) : ℝ) * |s - t| + |s - t| ≤ n * |s - t| := by nlinarith
        constructor <;> linarith [hb.1, hb.2]

/-- Packing values are nonnegative (from `expiry_cost_shelf_life_bound`). -/
theorem mpe_packing_nonneg (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (n : ℕ) :
    0 ≤ packing m n d y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 y n hn]
    · rw [not_lt] at hn
      rw [pr.2.1 y n hn]
      exact le_max_of_le_left (ih (n - 1) (by omega))

/-- With nonnegative demands, the packing value at the zero target is at most 0
(from `fixed_block_guarantee_root`). -/
theorem mpe_packing_zero_nonpos (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t)
    (n : ℕ) : packing m n d (fun _ => 0) ≤ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 _ n hn]
    · rw [not_lt] at hn
      rw [pr.2.1 _ n hn]
      refine max_le (ih (n - 1) (by omega)) ?_
      have hW : windowSurplus m d (fun _ => 0) (n - m) ≤ 0 := by
        unfold windowSurplus
        have : 0 ≤ ∑ j ∈ Finset.range m, d (n - m + j) := Finset.sum_nonneg (fun j _ => hd _)
        linarith
      have hP := ih (n - m) (by omega)
      linarith


/-! ## The one-period cost (copied from adjusted_target_lower_bound) -/

lemma mpe_int_mis (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p s : ℝ) :
    Integrable (fun x : ℝ => h * max 0 (s - x) + p * max 0 (x - s)) μ := by
  have h1 : Integrable (fun x : ℝ => max 0 (s - x)) μ := by
    have := ((integrable_const s).sub hint).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  have h2 : Integrable (fun x : ℝ => max 0 (x - s)) μ := by
    have := (hint.sub (integrable_const s)).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  exact (h1.const_mul h).add (h2.const_mul p)

/-- Right subgradient of `g` at `s`. -/
lemma mpe_g_right (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s y : ℝ) (_hsy : s ≤ y) :
    mismatch μ h p s + (y - s) * ((p + h) * (μ (Set.Iic s)).toReal - p) ≤ mismatch μ h p y := by
  unfold mismatch
  have hI : Integrable (fun x => (Set.Iic s).indicator (fun _ => (y - s) * (p + h)) x) μ :=
    (integrable_const _).indicator measurableSet_Iic
  have hpt : ∀ x, h * max 0 (s - x) + p * max 0 (x - s)
      + (Set.Iic s).indicator (fun _ => (y - s) * (p + h)) x - (y - s) * p
        ≤ h * max 0 (y - x) + p * max 0 (x - y) := by
    intro x
    have a1 := mul_le_mul_of_nonneg_left (le_max_right 0 (y - x)) hh
    have a2 := mul_nonneg hp (le_max_left 0 (x - y))
    have a3 := mul_le_mul_of_nonneg_left (le_max_right 0 (x - y)) hp
    have a4 := mul_nonneg hh (le_max_left 0 (y - x))
    by_cases hx : x ≤ s
    · rw [Set.indicator_of_mem (show x ∈ Set.Iic s from hx),
        max_eq_right (by linarith : (0 : ℝ) ≤ s - x), max_eq_left (by linarith : x - s ≤ 0)]
      linarith
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic s from hx),
        max_eq_left (by linarith [not_le.1 hx] : s - x ≤ 0),
        max_eq_right (by linarith [not_le.1 hx] : (0 : ℝ) ≤ x - s)]
      linarith
  have hmono : ∫ x, (h * max 0 (s - x) + p * max 0 (x - s)
      + (Set.Iic s).indicator (fun _ => (y - s) * (p + h)) x - (y - s) * p) ∂μ
        ≤ ∫ x, (h * max 0 (y - x) + p * max 0 (x - y)) ∂μ :=
    integral_mono (((mpe_int_mis μ hint h p s).add hI).sub (integrable_const ((y - s) * p)))
      (mpe_int_mis μ hint h p y) hpt
  rw [integral_sub, integral_add (mpe_int_mis μ hint h p s) hI,
    integral_indicator_const _ measurableSet_Iic, integral_const, probReal_univ, smul_eq_mul,
    smul_eq_mul, one_mul, measureReal_def] at hmono
  · linarith
  · exact (mpe_int_mis μ hint h p s).add hI
  · exact integrable_const _

/-- Left subgradient of `g` at `s`. -/
lemma mpe_g_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s y : ℝ) (_hys : y ≤ s) :
    mismatch μ h p s + (y - s) * ((p + h) * (μ (Set.Iio s)).toReal - p) ≤ mismatch μ h p y := by
  unfold mismatch
  have hI : Integrable (fun x => (Set.Iio s).indicator (fun _ => (y - s) * (p + h)) x) μ :=
    (integrable_const _).indicator measurableSet_Iio
  have hpt : ∀ x, h * max 0 (s - x) + p * max 0 (x - s)
      + (Set.Iio s).indicator (fun _ => (y - s) * (p + h)) x - (y - s) * p
        ≤ h * max 0 (y - x) + p * max 0 (x - y) := by
    intro x
    have a1 := mul_le_mul_of_nonneg_left (le_max_right 0 (y - x)) hh
    have a2 := mul_nonneg hp (le_max_left 0 (x - y))
    have a3 := mul_le_mul_of_nonneg_left (le_max_right 0 (x - y)) hp
    have a4 := mul_nonneg hh (le_max_left 0 (y - x))
    by_cases hx : x < s
    · rw [Set.indicator_of_mem (show x ∈ Set.Iio s from hx),
        max_eq_right (by linarith : (0 : ℝ) ≤ s - x), max_eq_left (by linarith : x - s ≤ 0)]
      linarith
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iio s from hx),
        max_eq_left (by linarith [not_lt.1 hx] : s - x ≤ 0),
        max_eq_right (by linarith [not_lt.1 hx] : (0 : ℝ) ≤ x - s)]
      linarith
  have hmono : ∫ x, (h * max 0 (s - x) + p * max 0 (x - s)
      + (Set.Iio s).indicator (fun _ => (y - s) * (p + h)) x - (y - s) * p) ∂μ
        ≤ ∫ x, (h * max 0 (y - x) + p * max 0 (x - y)) ∂μ :=
    integral_mono (((mpe_int_mis μ hint h p s).add hI).sub (integrable_const ((y - s) * p)))
      (mpe_int_mis μ hint h p y) hpt
  rw [integral_sub, integral_add (mpe_int_mis μ hint h p s) hI,
    integral_indicator_const _ measurableSet_Iio, integral_const, probReal_univ, smul_eq_mul,
    smul_eq_mul, one_mul, measureReal_def] at hmono
  · linarith
  · exact (mpe_int_mis μ hint h p s).add hI
  · exact integrable_const _

/-- The newsvendor target meets the critical fractile: `p / (p + h) ≤ F(z*)`. -/
theorem mpe_cdf_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (h p : ℝ) (hh : 0 < h)
    (hp : 0 < p) : p / (p + h) ≤ (μ (Set.Iic (nvTarget μ h p))).toReal := by
  have hρ1 : p / (p + h) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hcdf : ∀ y, (μ (Set.Iic y)).toReal = cdf μ y := fun y => by
    rw [cdf_eq_real, measureReal_def]
  have hne : {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal}.Nonempty := by
    obtain ⟨y, hy1, hy2⟩ :=
      (((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hρ1)).and (eventually_ge_atTop 0)).exists
    exact ⟨y, hy2, by rw [hcdf]; exact hy1.le⟩
  unfold nvTarget
  set z := sInf {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal}
  have hrc : Tendsto (cdf μ) (𝓝[>] z) (𝓝 (cdf μ z)) :=
    ((cdf μ).right_continuous z).tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have hev : ∀ᶠ y in 𝓝[>] z, p / (p + h) ≤ cdf μ y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt hne hy
    rw [← hcdf]
    exact ha.2.trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.Iic_subset_Iic.2 hay.le)))
  rw [hcdf]
  exact ge_of_tendsto hrc hev

/-- `g(min y z*) ≤ g(y)`. -/
lemma mpe_mis_min (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) (y : ℝ) :
    mismatch μ h p (min y (nvTarget μ h p)) ≤ mismatch μ h p y := by
  rcases le_total y (nvTarget μ h p) with hy | hy
  · rw [min_eq_left hy]
  · rw [min_eq_right hy]
    have h1 := mpe_g_right μ hint h p hh.le hp.le (nvTarget μ h p) y hy
    have h2 := mul_le_mul_of_nonneg_left (mpe_cdf_ge μ h p hh hp) (by linarith : (0 : ℝ) ≤ p + h)
    have e : (p + h) * (p / (p + h)) = p := by field_simp
    have h3 := mul_nonneg (sub_nonneg.2 hy)
      (by linarith : (0 : ℝ) ≤ (p + h) * (μ (Set.Iic (nvTarget μ h p))).toReal - p)
    linarith

lemma mpe_max0_lip (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]; exact abs_max_sub_max_le_abs a b 0

/-- `g` is Lipschitz with constant `h + p`. -/
lemma mpe_mis_lip (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s t : ℝ) :
    |mismatch μ h p s - mismatch μ h p t| ≤ (h + p) * |s - t| := by
  unfold mismatch
  rw [← integral_sub (mpe_int_mis μ hint h p s) (mpe_int_mis μ hint h p t)]
  have hb : ∀ x : ℝ, |h * max 0 (s - x) + p * max 0 (x - s)
      - (h * max 0 (t - x) + p * max 0 (x - t))| ≤ (h + p) * |s - t| := by
    intro x
    have k1 := mpe_max0_lip (s - x) (t - x)
    have k2 := mpe_max0_lip (x - s) (x - t)
    have e1 : (s - x) - (t - x) = s - t := by ring
    have e2 : (x - s) - (x - t) = -(s - t) := by ring
    rw [e1] at k1
    rw [e2, abs_neg] at k2
    have e3 : h * max 0 (s - x) + p * max 0 (x - s) - (h * max 0 (t - x) + p * max 0 (x - t)) =
        h * (max 0 (s - x) - max 0 (t - x)) + p * (max 0 (x - s) - max 0 (x - t)) := by ring
    rw [e3]
    calc _ ≤ |h * (max 0 (s - x) - max 0 (t - x))| + |p * (max 0 (x - s) - max 0 (x - t))| :=
          abs_add_le _ _
      _ = h * |max 0 (s - x) - max 0 (t - x)| + p * |max 0 (x - s) - max 0 (x - t)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg hp]
      _ ≤ h * |s - t| + p * |s - t| := by gcongr
      _ = (h + p) * |s - t| := by ring
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := (h + p) * |s - t|)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  rw [Real.norm_eq_abs] at this
  simpa using this

lemma mpe_mis_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) : Continuous (fun s => mismatch μ h p s) :=
  (LipschitzWith.of_dist_le' (K := h + p) (fun s t => by
    simpa only [Real.dist_eq] using mpe_mis_lip μ hint h p hh hp s t)).continuous


/-! ## The long-run expiry rate `W`: bounds on its increments -/

section rate
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ)

theorem mpe_int_packing (hμ : μ (Set.Iio 0) = 0) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (σ : ℝ) :
    Integrable (fun ω => packing m n (fun k => S.D k ω) (fun _ => σ)) S.P := by
  have hmeas : Measurable (fun ω => packing m n (fun k => S.D k ω) (fun _ => σ)) :=
    mpe_packing_meas2 m hm (fun k ω => S.D k ω) (fun _ => σ) measurable_const n
      (fun k _ => mpe_D_meas S k)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (n * |σ|) ?_
  filter_upwards [mpe_demand_nonneg hμ S] with ω hω
  have h0 : packing m n (fun k => S.D k ω) (fun _ => 0) = 0 :=
    le_antisymm (mpe_packing_zero_nonpos m hm _ (fun k => hω _) n) (mpe_packing_nonneg m hm _ _ n)
  have h1 := mpe_packing_lip m hm (fun k => S.D k ω) σ 0 n
  rw [h0, sub_zero, sub_zero] at h1
  rw [Real.norm_eq_abs]; exact h1

/-- Passing a bound on block differences to the limit. -/
theorem mpe_lim_le (A B : ℕ → ℝ) (a b c K : ℝ) (hA : Tendsto (fun n : ℕ => A n / n) atTop (𝓝 a))
    (hB : Tendsto (fun n : ℕ => B n / n) atTop (𝓝 b))
    (hn : ∀ n : ℕ, 1 ≤ n → A n - B n ≤ n * c + K) : a - b ≤ c := by
  have hR : Tendsto (fun n : ℕ => c + K * (1 / (n : ℝ))) atTop (𝓝 (c + K * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat)
  rw [mul_zero, add_zero] at hR
  refine le_of_tendsto_of_tendsto (hA.sub hB) hR ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have := hn n hn1
  rw [← sub_div, div_le_iff₀ hnpos]
  have e : (c + K * (1 / (n : ℝ))) * n = n * c + K := by field_simp
  rw [e]; exact this

/-- `W(s') - W(s) ≤ (s' - s) P(D < s')` for `0 ≤ s ≤ s'`. -/
theorem mpe_W_count (hμ : μ (Set.Iio 0) = 0) (m : ℕ) (hm : 1 ≤ m) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ)))
    (s s' : ℝ) (hs : 0 ≤ s) (hss : s ≤ s') :
    W s' - W s ≤ (s' - s) * (μ (Set.Iio s')).toReal := by
  refine mpe_lim_le _ _ _ _ _ 0 (hW s' (hs.trans hss)) (hW s hs) (fun n _ => ?_)
  rw [add_zero, ← integral_sub (mpe_int_packing S hμ m hm n s') (mpe_int_packing S hμ m hm n s)]
  have hind : ∀ t, Integrable (fun ω => if S.D t ω < s' then (1 : ℝ) else 0) S.P := fun t =>
    Integrable.of_bound ((Measurable.ite (measurableSet_lt (mpe_D_meas S t) measurable_const)
      measurable_const measurable_const).aestronglyMeasurable) 1
      (ae_of_all _ (fun ω => by split_ifs <;> norm_num))
  have hint : Integrable (fun ω => (s' - s) *
      ∑ t ∈ Finset.range n, (if S.D t ω < s' then (1 : ℝ) else 0)) S.P :=
    (integrable_finsetSum _ (fun t _ => hind t)).const_mul _
  have hle : ∫ ω, (packing m n (fun k => S.D k ω) (fun _ => s') -
      packing m n (fun k => S.D k ω) (fun _ => s)) ∂S.P ≤
      ∫ ω, (s' - s) * ∑ t ∈ Finset.range n, (if S.D t ω < s' then (1 : ℝ) else 0) ∂S.P := by
    refine integral_mono_ae ((mpe_int_packing S hμ m hm n s').sub
      (mpe_int_packing S hμ m hm n s)) hint ?_
    filter_upwards [mpe_demand_nonneg hμ S] with ω hω
    exact mpe_count_bound m hm (fun k => S.D k ω) hω s s' hs hss n
  refine hle.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ (fun t _ => hind t)]
  have e : ∀ t ∈ Finset.range n, ∫ ω, (if S.D t ω < s' then (1 : ℝ) else 0) ∂S.P =
      (μ (Set.Iio s')).toReal := by
    intro t _
    have e1 : (fun ω => if S.D t ω < s' then (1 : ℝ) else 0) =
        Set.indicator {ω | S.D t ω < s'} 1 := by
      funext ω; simp [Set.indicator_apply]
    rw [e1, integral_indicator_one (measurableSet_lt (mpe_D_meas S t) measurable_const),
      measureReal_def]
    have e2 : S.P {ω | S.D t ω < s'} = μ (Set.Iio s') := by
      have := Measure.map_apply (μ := S.P) (mpe_D_meas S t) (measurableSet_Iio (a := s'))
      rw [S.law t] at this
      exact this.symm
    rw [e2]
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- `W(y) - W(s) ≤ m̄(y) (y - s)` for `y, s ∈ [0, z]`, with `m̄(y)` the mean mark of a fresh
clearing cycle. -/
theorem mpe_W_sub (hμ : μ (Set.Iio 0) = 0) (m : ℕ) (hm : 1 ≤ m) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ)))
    (z : ℝ) (hq : (μ (Set.Iio z)).toReal < 1) (y s : ℝ) (hy0 : 0 ≤ y) (hyz : y ≤ z)
    (hs0 : 0 ≤ s) (hsz : s ≤ z) :
    W y - W s ≤ (∫ x, reversedFirstMark m (clearingLength x z 0) x y z
      ∂(Measure.infinitePi (fun _ : ℕ => μ))) * (y - s) := by
  set ν := Measure.infinitePi (fun _ : ℕ => μ) with hν
  set mbar := ∫ x, reversedFirstMark m (clearingLength x z 0) x y z ∂ν with hmbar
  set q := (μ (Set.Iio z)).toReal with hqdef
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  refine mpe_lim_le _ _ _ _ _ (|y - s| * (1 / (1 - q))) (hW y hy0) (hW s hs0) (fun n _ => ?_)
  rw [← integral_sub (mpe_int_packing S hμ m hm n y) (mpe_int_packing S hμ m hm n s)]
  have hfm : Measurable (fun q : (ℕ → ℝ) × ℝ => reversedFirstMark m (clearingLength q.1 z 0) q.1 q.2 z) :=
    mpe_mark_meas m hm z (fun x => clearingLength x z 0) (mpe_N_meas z)
  have hgm : Measurable (fun q : (ℕ → ℝ) × ℝ => reversedFirstMark m (n - 0) q.1 q.2 z) :=
    mpe_mark_meas m hm z (fun _ => n - 0) measurable_const
  have hX : ∀ t, Measurable (fun ω i => S.D (t + i) ω) := fun t =>
    measurable_pi_lambda _ (fun i => mpe_D_meas S (t + i))
  have hM0m : ∀ t, Measurable (fun ω => reversedFirstMark m (clearingLength
      (fun i => S.D (t + i) ω) z 0) (fun i => S.D (t + i) ω) y z) := fun t =>
    hfm.comp ((hX t).prodMk measurable_const)
  have hM0i : ∀ t, Integrable (fun ω => reversedFirstMark m (clearingLength
      (fun i => S.D (t + i) ω) z 0) (fun i => S.D (t + i) ω) y z) S.P := fun t =>
    Integrable.of_bound (hM0m t).aestronglyMeasurable 1 (ae_of_all _ (fun ω => by
      rcases mpe_mark01 m hm (clearingLength (fun i => S.D (t + i) ω) z 0)
        (fun i => S.D (t + i) ω) y z with h | h <;> rw [h] <;> norm_num))
  set E : ℕ → Set S.Ω := fun t => {ω | ∀ i < n - t, S.D (t + i) ω < z} with hE
  have hEm : ∀ t, MeasurableSet (E t) := fun t => by
    have : E t = ⋂ i ∈ Finset.range (n - t), S.D (t + i) ⁻¹' Set.Iio z := by
      ext ω; simp [hE]
    rw [this]
    exact Finset.measurableSet_biInter _ (fun i _ => (mpe_D_meas S _) measurableSet_Iio)
  have hEi : ∀ t, Integrable ((E t).indicator (fun _ => (1 : ℝ))) S.P := fun t =>
    (integrable_const 1).indicator (hEm t)
  -- the pathwise bound
  have hpath : ∀ᵐ ω ∂S.P, packing m n (fun k => S.D k ω) (fun _ => y) -
      packing m n (fun k => S.D k ω) (fun _ => s) ≤
      (y - s) * ∑ t ∈ Finset.range n, reversedFirstMark m (clearingLength
        (fun i => S.D (t + i) ω) z 0) (fun i => S.D (t + i) ω) y z +
      |y - s| * ∑ t ∈ Finset.range n, (E t).indicator (fun _ => (1 : ℝ)) ω := by
    filter_upwards [mpe_demand_nonneg hμ S] with ω hω
    have h1 := mpe_P_sub m hm n (fun k => S.D k ω) y z s hyz hsz
    have h2 : ∀ t ∈ Finset.range n,
        |reversedFirstMark m (n - t) (fun i => S.D (t + i) ω) y z -
          reversedFirstMark m (clearingLength (fun i => S.D (t + i) ω) z 0)
            (fun i => S.D (t + i) ω) y z| ≤ (E t).indicator (fun _ => (1 : ℝ)) ω := by
      intro t ht
      by_cases hEt : ω ∈ E t
      · rw [Set.indicator_of_mem hEt]
        rcases mpe_mark01 m hm (n - t) (fun i => S.D (t + i) ω) y z with ha | ha <;>
        rcases mpe_mark01 m hm (clearingLength (fun i => S.D (t + i) ω) z 0)
          (fun i => S.D (t + i) ω) y z with hb | hb <;> rw [ha, hb] <;> norm_num
      · rw [Set.indicator_of_notMem hEt]
        simp only [hE, Set.mem_ofPred_eq, not_forall, not_lt] at hEt
        obtain ⟨i, hi, hzi⟩ := hEt
        have hCL : clearingLength (fun k => S.D k ω) z t ≠ 0 := by
          intro h0
          have := (mpe_CL_eq_zero_iff (fun k => S.D k ω) z t).1 h0 i
          linarith
        obtain ⟨M, hM⟩ : ∃ M, clearingLength (fun k => S.D k ω) z t = M + 1 :=
          ⟨_, (Nat.succ_pred_eq_of_ne_zero hCL).symm⟩
        have hMs := (mpe_CL_eq_succ_iff (fun k => S.D k ω) z t M).1 hM
        have hMi : M ≤ i := by
          by_contra hcon
          have := hMs.2 i (by omega)
          linarith
        have hsh : clearingLength (fun i => S.D (t + i) ω) z 0 =
            clearingLength (fun k => S.D k ω) z t := mpe_CL_shift (fun k => S.D k ω) z t
        rw [hsh, hM, mpe_cycle_M m hm (fun k => S.D k ω) hω z y hyz t (M + 1) n
          (by omega) (by omega) (by rw [show t + (M + 1) - 1 = t + M by omega]; exact hMs.1),
          sub_self, abs_zero]
    have h3 : |∑ t ∈ Finset.range n, reversedFirstMark m (n - t) (fun i => S.D (t + i) ω) y z -
        ∑ t ∈ Finset.range n, reversedFirstMark m (clearingLength (fun i => S.D (t + i) ω) z 0)
          (fun i => S.D (t + i) ω) y z| ≤
        ∑ t ∈ Finset.range n, (E t).indicator (fun _ => (1 : ℝ)) ω := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h2)
    set A := ∑ t ∈ Finset.range n, reversedFirstMark m (n - t) (fun i => S.D (t + i) ω) y z
    set B := ∑ t ∈ Finset.range n, reversedFirstMark m (clearingLength
      (fun i => S.D (t + i) ω) z 0) (fun i => S.D (t + i) ω) y z
    set U := ∑ t ∈ Finset.range n, (E t).indicator (fun _ => (1 : ℝ)) ω
    have h4 : (A - B) * (y - s) ≤ |y - s| * U := by
      calc (A - B) * (y - s) ≤ |(A - B) * (y - s)| := le_abs_self _
        _ = |A - B| * |y - s| := abs_mul _ _
        _ ≤ U * |y - s| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
        _ = |y - s| * U := mul_comm _ _
    have h5 : packing m n (fun k => S.D k ω) (fun _ => y) -
        packing m n (fun k => S.D k ω) (fun _ => s) ≤ A * (y - s) := h1
    nlinarith
  have hint : Integrable (fun ω => (y - s) * ∑ t ∈ Finset.range n, reversedFirstMark m
      (clearingLength (fun i => S.D (t + i) ω) z 0) (fun i => S.D (t + i) ω) y z +
      |y - s| * ∑ t ∈ Finset.range n, (E t).indicator (fun _ => (1 : ℝ)) ω) S.P :=
    ((integrable_finsetSum _ (fun t _ => hM0i t)).const_mul _).add
      ((integrable_finsetSum _ (fun t _ => hEi t)).const_mul _)
  refine (integral_mono_ae ((mpe_int_packing S hμ m hm n y).sub
    (mpe_int_packing S hμ m hm n s)) hint hpath).trans ?_
  rw [integral_add ((integrable_finsetSum _ (fun t _ => hM0i t)).const_mul _)
    ((integrable_finsetSum _ (fun t _ => hEi t)).const_mul _), integral_const_mul,
    integral_const_mul, integral_finsetSum _ (fun t _ => hM0i t),
    integral_finsetSum _ (fun t _ => hEi t)]
  have eM : ∀ t ∈ Finset.range n, ∫ ω, reversedFirstMark m (clearingLength
      (fun i => S.D (t + i) ω) z 0) (fun i => S.D (t + i) ω) y z ∂S.P = mbar := by
    intro t _
    have hf1 : Measurable (fun x : ℕ → ℝ => reversedFirstMark m (clearingLength x z 0) x y z) :=
      hfm.comp (measurable_id.prodMk measurable_const)
    rw [hmbar, hν, ← mpe_law_shift S t]
    exact (integral_map (hX t).aemeasurable hf1.aestronglyMeasurable).symm
  have eE : ∀ t ∈ Finset.range n, ∫ ω, (E t).indicator (fun _ => (1 : ℝ)) ω ∂S.P =
      q ^ (n - t) := by
    intro t _
    rw [integral_indicator_const _ (hEm t), smul_eq_mul, mul_one, measureReal_def]
    simp only [hE]
    rw [mpe_box_low S t (n - t) z, ENNReal.toReal_pow]
  rw [Finset.sum_congr rfl eM, Finset.sum_congr rfl eE, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have hgeom : ∑ t ∈ Finset.range n, q ^ (n - t) ≤ 1 / (1 - q) := by
    have e1 : ∑ t ∈ Finset.range n, q ^ (n - t) = ∑ t ∈ Finset.range n, q ^ (t + 1) := by
      rw [← Finset.sum_range_reflect (fun t => q ^ (t + 1)) n]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [Finset.mem_range] at ht
      congr 1
      omega
    rw [e1]
    have e2 : ∑ t ∈ Finset.range n, q ^ (t + 1) ≤ ∑ t ∈ Finset.Ico 0 n, q ^ t := by
      rw [← Finset.range_eq_Ico]
      exact Finset.sum_le_sum (fun t _ => by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq0 t) hq.le)
    have e3 := geom_sum_Ico_le_of_lt_one hq0 hq (m := 0) (n := n)
    rw [pow_zero] at e3
    linarith
  have := mul_le_mul_of_nonneg_left hgeom (abs_nonneg (y - s))
  nlinarith

end rate

/-! ## Cycle events (copied from marks_procedure_draws) -/

section cyc
variable {μ : Measure ℝ} (S : DemandEnv μ)


/-- The event that the clearing cycle starting at `k` has length `N`. -/
def mpe_cycleEvent (z : ℝ) (k N : ℕ) : Set S.Ω :=
  {ω | clearingLength (fun i => S.D i ω) z k = N}

/-- `{N(k) = M + 1} ∈ 𝓕_{k+M+1}`. -/
theorem mpe_E_succ_meas (z : ℝ) (k M : ℕ) :
    MeasurableSet[S.𝓕 (k + (M + 1))] (mpe_cycleEvent S z k (M + 1)) := by
  have hset : mpe_cycleEvent S z k (M + 1) =
      (S.D (k + M) ⁻¹' Set.Ici z) ∩ {ω | ∀ i < M, S.D (k + i) ω < z} := by
    ext ω
    simp only [mpe_cycleEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Ici]
    exact mpe_CL_eq_succ_iff _ z k M
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · exact S.𝓕.mono (by omega) _ ((S.meas (k + M)) measurableSet_Ici)
  · exact S.𝓕.mono (by omega) _ (mpe_A_meas S z k M)

/-- `{N(k) = N}` is measurable. -/
theorem mpe_E_meas (z : ℝ) (k N : ℕ) : MeasurableSet (mpe_cycleEvent S z k N) := by
  cases N with
  | zero =>
    have hset : mpe_cycleEvent S z k 0 = ⋂ i, S.D (k + i) ⁻¹' Set.Iio z := by
      ext ω
      simp only [mpe_cycleEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iio]
      exact mpe_CL_eq_zero_iff _ z k
    rw [hset]
    exact MeasurableSet.iInter (fun i => mpe_D_meas S (k + i) measurableSet_Iio)
  | succ M => exact S.𝓕.le (k + (M + 1)) _ (mpe_E_succ_meas S z k M)


end cyc

/-! ## The mean slope estimate is a subgradient of `C = g + w W` on `[0, z]` -/

section subgrad
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem mpe_int_ind (y : ℝ) (strict : Prop) [Decidable strict] (hs : strict → False) :
    ∫ x, (if x 0 ≤ y then (1 : ℝ) else 0) ∂(Measure.infinitePi (fun _ : ℕ => μ)) =
      (μ (Set.Iic y)).toReal := by
  have e1 : (fun x : ℕ → ℝ => if x 0 ≤ y then (1 : ℝ) else 0) =
      Set.indicator {x : ℕ → ℝ | x 0 ≤ y} 1 := by
    funext x; simp [Set.indicator_apply]
  rw [e1, integral_indicator_one (measurableSet_le (measurable_pi_apply 0) measurable_const),
    measureReal_def]
  have := Measure.map_apply (μ := Measure.infinitePi (fun _ : ℕ => μ)) (measurable_pi_apply 0)
    (measurableSet_Iic (a := y))
  rw [Measure.infinitePi_map_eval] at this
  rw [this]; rfl

theorem mpe_int_ind_lt (y : ℝ) :
    ∫ x, (if x 0 < y then (1 : ℝ) else 0) ∂(Measure.infinitePi (fun _ : ℕ => μ)) =
      (μ (Set.Iio y)).toReal := by
  have e1 : (fun x : ℕ → ℝ => if x 0 < y then (1 : ℝ) else 0) =
      Set.indicator {x : ℕ → ℝ | x 0 < y} 1 := by
    funext x; simp [Set.indicator_apply]
  rw [e1, integral_indicator_one (measurableSet_lt (measurable_pi_apply 0) measurable_const),
    measureReal_def]
  have := Measure.map_apply (μ := Measure.infinitePi (fun _ : ℕ => μ)) (measurable_pi_apply 0)
    (measurableSet_Iio (a := y))
  rw [Measure.infinitePi_map_eval] at this
  rw [this]; rfl

theorem mpe_c_eq (m : ℕ) (hm : 1 ≤ m) (h p w z y : ℝ) :
    ∫ x, mpeG m h p w z x y ∂(Measure.infinitePi (fun _ : ℕ => μ)) =
      (p + h) * (if y < z then (μ (Set.Iic y)).toReal else (μ (Set.Iio y)).toReal) - p +
        w * ∫ x, reversedFirstMark m (clearingLength x z 0) x y z
          ∂(Measure.infinitePi (fun _ : ℕ => μ)) := by
  set ν := Measure.infinitePi (fun _ : ℕ => μ) with hν
  simp only [mpe_G_eq]
  have hMm : Measurable (fun x : ℕ → ℝ => reversedFirstMark m (clearingLength x z 0) x y z) :=
    (mpe_mark_meas m hm z (fun x => clearingLength x z 0) (mpe_N_meas z)).comp
      (measurable_id.prodMk measurable_const)
  have hM : Integrable (fun x : ℕ → ℝ => reversedFirstMark m (clearingLength x z 0) x y z) ν :=
    Integrable.of_bound hMm.aestronglyMeasurable 1 (ae_of_all _ (fun x => by
      rcases mpe_mark01 m hm (clearingLength x z 0) x y z with h | h <;> rw [h] <;> norm_num))
  by_cases hyz : y < z
  · simp only [hyz, if_true]
    have hI : Integrable (fun x : ℕ → ℝ => if x 0 ≤ y then (1 : ℝ) else 0) ν :=
      Integrable.of_bound (Measurable.ite (measurableSet_le (measurable_pi_apply 0)
        measurable_const) measurable_const measurable_const).aestronglyMeasurable 1
        (ae_of_all _ (fun x => by split_ifs <;> norm_num))
    have i1 : Integrable (fun x : ℕ → ℝ => (p + h) * (if x 0 ≤ y then (1 : ℝ) else 0) - p) ν :=
      (hI.const_mul _).sub (integrable_const _)
    have i2 : Integrable (fun x : ℕ → ℝ => (p + h) * (if x 0 ≤ y then (1 : ℝ) else 0)) ν :=
      hI.const_mul _
    have i3 : Integrable (fun x : ℕ → ℝ =>
        w * reversedFirstMark m (clearingLength x z 0) x y z) ν := hM.const_mul _
    rw [integral_add i1 i3, integral_sub i2 (integrable_const _), integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      mpe_int_ind y False (fun h => h)]
  · simp only [hyz, if_false]
    have hI : Integrable (fun x : ℕ → ℝ => if x 0 < y then (1 : ℝ) else 0) ν :=
      Integrable.of_bound (Measurable.ite (measurableSet_lt (measurable_pi_apply 0)
        measurable_const) measurable_const measurable_const).aestronglyMeasurable 1
        (ae_of_all _ (fun x => by split_ifs <;> norm_num))
    have i1 : Integrable (fun x : ℕ → ℝ => (p + h) * (if x 0 < y then (1 : ℝ) else 0) - p) ν :=
      (hI.const_mul _).sub (integrable_const _)
    have i2 : Integrable (fun x : ℕ → ℝ => (p + h) * (if x 0 < y then (1 : ℝ) else 0)) ν :=
      hI.const_mul _
    have i3 : Integrable (fun x : ℕ → ℝ =>
        w * reversedFirstMark m (clearingLength x z 0) x y z) ν := hM.const_mul _
    rw [integral_add i1 i3, integral_sub i2 (integrable_const _), integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, mpe_int_ind_lt y]

/-- The subgradient inequality `C(y) - C(s) ≤ c(y) (y - s)` on `[0, z]`. -/
theorem mpe_subgrad (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m)
    (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (S : DemandEnv μ) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ)))
    (z : ℝ) (hq : (μ (Set.Iio z)).toReal < 1) (y s : ℝ) (hy0 : 0 ≤ y) (hyz : y ≤ z)
    (hs0 : 0 ≤ s) (hsz : s ≤ z) :
    (mismatch μ h p y + w * W y) - (mismatch μ h p s + w * W s) ≤
      (∫ x, mpeG m h p w z x y ∂(Measure.infinitePi (fun _ : ℕ => μ))) * (y - s) := by
  rw [mpe_c_eq m hm h p w z y]
  have hWs := mpe_W_sub S hμ m hm W hW z hq y s hy0 hyz hs0 hsz
  have hg : mismatch μ h p y - mismatch μ h p s ≤
      ((p + h) * (if y < z then (μ (Set.Iic y)).toReal else (μ (Set.Iio y)).toReal) - p) *
        (y - s) := by
    rcases le_or_gt s y with hsy | hsy
    · have h1 := mpe_g_left μ hint h p hh.le hp.le y s hsy
      have hF : (μ (Set.Iio y)).toReal ≤
          (if y < z then (μ (Set.Iic y)).toReal else (μ (Set.Iio y)).toReal) := by
        split_ifs
        · exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.Iio_subset_Iic_self)
        · exact le_rfl
      have h2 := mul_le_mul_of_nonneg_right
        (show (p + h) * (μ (Set.Iio y)).toReal - p ≤ (p + h) *
          (if y < z then (μ (Set.Iic y)).toReal else (μ (Set.Iio y)).toReal) - p by nlinarith)
        (show (0 : ℝ) ≤ y - s by linarith)
      nlinarith
    · have hyz' : y < z := lt_of_lt_of_le hsy hsz
      have h1 := mpe_g_right μ hint h p hh.le hp.le y s hsy.le
      rw [if_pos hyz']
      nlinarith
  have hwW := mul_le_mul_of_nonneg_left hWs hw
  nlinarith

end subgrad

/-! ## The procedure as an iteration on (level, position) -/

/-- One iteration of the procedure from the state `(level, position)`. -/
noncomputable def mpeIter (m : ℕ) (h p w ℓ z η : ℝ) (ξ : ℕ → ℝ) (st : ℝ × ℕ) : ℝ × ℕ :=
  (max ℓ (min z (st.1 - η * markStep m h p w z ξ st.2 st.1)), st.2 + clearingLength ξ z st.2)

theorem mpe_markState_eq (m : ℕ) (h p w ℓ z η : ℝ) (ξ : ℕ → ℝ) (j : ℕ) :
    markState m h p w ℓ z η ξ j = (mpeIter m h p w ℓ z η ξ)^[j] (ℓ, 0) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem mpe_iter_mem (m : ℕ) (h p w ℓ z η : ℝ) (hℓz : ℓ ≤ z) (ξ : ℕ → ℝ) :
    ∀ j (st : ℝ × ℕ), st.1 ∈ Set.Icc ℓ z → ((mpeIter m h p w ℓ z η ξ)^[j] st).1 ∈ Set.Icc ℓ z := by
  intro j
  induction j with
  | zero => intro st hst; exact hst
  | succ j ih =>
    intro st _
    rw [Function.iterate_succ_apply']
    exact ⟨le_max_left _ _, max_le hℓz (min_le_left _ _)⟩

/-- The potential `2η Σ_{j<n} (φ(s_j) - φ(a)) + (s_n - a)²` along the iteration. -/
noncomputable def mpeT (m : ℕ) (h p w ℓ z η : ℝ) (φ : ℝ → ℝ) (a : ℝ) (ξ : ℕ → ℝ) (n : ℕ)
    (st : ℝ × ℕ) : ℝ :=
  2 * η * ∑ j ∈ Finset.range n, (φ ((mpeIter m h p w ℓ z η ξ)^[j] st).1 - φ a) +
    (((mpeIter m h p w ℓ z η ξ)^[n] st).1 - a) ^ 2

theorem mpeT_succ (m : ℕ) (h p w ℓ z η : ℝ) (φ : ℝ → ℝ) (a : ℝ) (ξ : ℕ → ℝ) (n : ℕ)
    (st : ℝ × ℕ) :
    mpeT m h p w ℓ z η φ a ξ (n + 1) st =
      2 * η * (φ st.1 - φ a) + mpeT m h p w ℓ z η φ a ξ n (mpeIter m h p w ℓ z η ξ st) := by
  unfold mpeT
  rw [Finset.sum_range_succ', Function.iterate_succ_apply]
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
  ring

theorem mpeT_nonneg (m : ℕ) (h p w ℓ z η : ℝ) (hℓz : ℓ ≤ z) (hη : 0 ≤ η) (φ : ℝ → ℝ) (a : ℝ)
    (hmin : ∀ y ∈ Set.Icc ℓ z, φ a ≤ φ y) (ξ : ℕ → ℝ) (n : ℕ) (st : ℝ × ℕ)
    (hst : st.1 ∈ Set.Icc ℓ z) : 0 ≤ mpeT m h p w ℓ z η φ a ξ n st := by
  unfold mpeT
  have h1 : 0 ≤ ∑ j ∈ Finset.range n, (φ ((mpeIter m h p w ℓ z η ξ)^[j] st).1 - φ a) :=
    Finset.sum_nonneg (fun j _ => sub_nonneg.2 (hmin _ (mpe_iter_mem m h p w ℓ z η hℓz ξ j st hst)))
  have h2 := sq_nonneg (((mpeIter m h p w ℓ z η ξ)^[n] st).1 - a)
  have h3 : 0 ≤ 2 * η := by linarith
  nlinarith

/-- Projection onto `[ℓ, z]` does not increase the distance to a point of `[ℓ, z]`. -/
theorem mpe_proj_sq (ℓ z a u : ℝ) (ha : a ∈ Set.Icc ℓ z) (hℓz : ℓ ≤ z) :
    (max ℓ (min z u) - a) ^ 2 ≤ (u - a) ^ 2 := by
  obtain ⟨ha1, ha2⟩ := ha
  rcases le_total u z with huz | huz
  · rw [min_eq_right huz]
    rcases le_total ℓ u with hlu | hlu
    · rw [max_eq_right hlu]
    · rw [max_eq_left hlu]; nlinarith
  · rw [min_eq_left huz, max_eq_right hℓz]; nlinarith

theorem mpe_meas_pi {Ω : Type*} (mΩ : MeasurableSpace Ω) (f : Ω → ℕ → ℝ)
    (hf : ∀ i, Measurable[mΩ] (fun ω => f ω i)) : Measurable[mΩ] f := by
  letI := mΩ
  exact measurable_pi_lambda f hf

theorem mpe_intB {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hC ω))

/-- `P(no clearing demand from k on) = 0`. -/
theorem mpe_stuck {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (z : ℝ)
    (hq : μ (Set.Iio z) < 1) (k : ℕ) :
    S.P (mpe_cycleEvent S z k 0) = 0 := by
  apply le_antisymm _ zero_le
  refine ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (fun M => ?_)
  calc S.P (mpe_cycleEvent S z k 0) ≤ S.P {ω | ∀ j < M, S.D (k + j) ω < z} :=
        measure_mono (fun ω hω => fun j _ => (mpe_CL_eq_zero_iff _ z k).1 hω j)
    _ = μ (Set.Iio z) ^ M := mpe_box_low S k M z

/-! ## The projected subgradient bound, by induction on the number of iterations -/

section main
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ)

theorem mpe_main (m : ℕ) (hm : 1 ≤ m) (h p w ℓ z η a Hc : ℝ) (φ : ℝ → ℝ) (hφc : Continuous φ)
    (hℓz : ℓ ≤ z) (hη : 0 ≤ η) (ha : a ∈ Set.Icc ℓ z)
    (hmin : ∀ y ∈ Set.Icc ℓ z, φ a ≤ φ y)
    (hGb : ∀ x y, |mpeG m h p w z x y| ≤ Hc)
    (hsub : ∀ y ∈ Set.Icc ℓ z, φ y - φ a ≤
      (∫ x, mpeG m h p w z x y ∂(Measure.infinitePi (fun _ : ℕ => μ))) * (y - a))
    (hq : μ (Set.Iio z) < 1) :
    ∀ n k (B : Set S.Ω) (Y : S.Ω → ℝ), MeasurableSet[S.𝓕 k] B → Measurable[S.𝓕 k] Y →
      (∀ ω, Y ω ∈ Set.Icc ℓ z) →
      ∫⁻ ω in B, ENNReal.ofReal (mpeT m h p w ℓ z η φ a (fun i => S.D i ω) n (Y ω, k)) ∂S.P
        ≤ ∫⁻ ω in B, ENNReal.ofReal ((Y ω - a) ^ 2 + n * (η ^ 2 * Hc ^ 2)) ∂S.P := by
  set ν := Measure.infinitePi (fun _ : ℕ => μ) with hν
  intro n
  induction n with
  | zero =>
    intro k B Y _ _ _
    refine lintegral_mono (fun ω => ?_)
    simp [mpeT]
  | succ n ih =>
    intro k B Y hB hY hYb
    have hBm : MeasurableSet B := S.𝓕.le k _ hB
    have hYm : Measurable Y := hY.mono (S.𝓕.le k) le_rfl
    have hX : Measurable (fun ω i => S.D (k + i) ω) :=
      measurable_pi_lambda _ (fun i => mpe_D_meas S (k + i))
    obtain ⟨G, hG⟩ : ∃ G : S.Ω → ℝ,
        G = fun ω => mpeG m h p w z (fun i => S.D (k + i) ω) (Y ω) := ⟨_, rfl⟩
    obtain ⟨s1, hs1⟩ : ∃ s1 : S.Ω → ℝ, s1 = fun ω => max ℓ (min z (Y ω - η * G ω)) := ⟨_, rfl⟩
    have hGm : Measurable G := by
      rw [hG]; exact (mpe_G_meas m hm h p w z).comp (hX.prodMk hYm)
    have hGb' : ∀ ω, |G ω| ≤ Hc := fun ω => by rw [hG]; exact hGb _ _
    have hs1m : Measurable s1 := by
      rw [hs1]
      exact measurable_const.max (measurable_const.min (hYm.sub (measurable_const.mul hGm)))
    have hs1b : ∀ ω, s1 ω ∈ Set.Icc ℓ z := fun ω => by
      rw [hs1]; exact ⟨le_max_left _ _, max_le hℓz (min_le_left _ _)⟩
    have hfirst : ∀ ω, mpeIter m h p w ℓ z η (fun i => S.D i ω) (Y ω, k) =
        (s1 ω, k + clearingLength (fun i => S.D i ω) z k) := by
      intro ω
      rw [hs1, hG]
      unfold mpeIter
      rw [mpe_step_shift]
    have hstep : ∀ ω, mpeT m h p w ℓ z η φ a (fun i => S.D i ω) (n + 1) (Y ω, k) =
        2 * η * (φ (Y ω) - φ a) + mpeT m h p w ℓ z η φ a (fun i => S.D i ω) n
          (s1 ω, k + clearingLength (fun i => S.D i ω) z k) := by
      intro ω; rw [mpeT_succ, hfirst]
    -- Step 1: split off the first iteration
    have hAm : Measurable (fun ω => 2 * η * (φ (Y ω) - φ a)) :=
      measurable_const.mul ((hφc.measurable.comp hYm).sub measurable_const)
    have h1 : ∫⁻ ω in B, ENNReal.ofReal
          (mpeT m h p w ℓ z η φ a (fun i => S.D i ω) (n + 1) (Y ω, k)) ∂S.P ≤
        ∫⁻ ω in B, ENNReal.ofReal (2 * η * (φ (Y ω) - φ a)) ∂S.P +
        ∫⁻ ω in B, ENNReal.ofReal (mpeT m h p w ℓ z η φ a (fun i => S.D i ω) n
          (s1 ω, k + clearingLength (fun i => S.D i ω) z k)) ∂S.P := by
      rw [← lintegral_add_left hAm.ennreal_ofReal]
      refine lintegral_mono (fun ω => ?_)
      rw [hstep]
      exact ENNReal.ofReal_add_le
    -- Step 2: the remaining iterations, split by the length of the first cycle
    have h2 : ∫⁻ ω in B, ENNReal.ofReal (mpeT m h p w ℓ z η φ a (fun i => S.D i ω) n
          (s1 ω, k + clearingLength (fun i => S.D i ω) z k)) ∂S.P ≤
        ∫⁻ ω in B, ENNReal.ofReal ((s1 ω - a) ^ 2 + n * (η ^ 2 * Hc ^ 2)) ∂S.P := by
      have hBE : ∀ N, MeasurableSet (B ∩ mpe_cycleEvent S z k N) :=
        fun N => hBm.inter (mpe_E_meas S z k N)
      have hdisj : Pairwise (Function.onFun Disjoint fun N => B ∩ mpe_cycleEvent S z k N) := by
        intro N N' hNN'
        refine Set.disjoint_left.2 (fun ω h1 h2 => hNN' ?_)
        exact h1.2.symm.trans h2.2
      have hU : ⋃ N, B ∩ mpe_cycleEvent S z k N = B := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun ⟨_, hb, _⟩ => hb, fun hb => ⟨_, hb, rfl⟩⟩
      have hdec : ∀ g : S.Ω → ℝ≥0∞, ∫⁻ ω in B, g ω ∂S.P =
          ∑' N, ∫⁻ ω in B ∩ mpe_cycleEvent S z k N, g ω ∂S.P := by
        intro g
        rw [← lintegral_iUnion hBE hdisj, hU]
      rw [hdec, hdec]
      refine ENNReal.tsum_le_tsum (fun N => ?_)
      cases N with
      | zero =>
        have h0 : S.P (B ∩ mpe_cycleEvent S z k 0) = 0 :=
          measure_mono_null Set.inter_subset_right (mpe_stuck S z hq k)
        rw [setLIntegral_measure_zero _ _ h0]
        exact zero_le
      | succ M =>
        obtain ⟨Y', hY'⟩ : ∃ Y' : S.Ω → ℝ, Y' = fun ω => max ℓ (min z (Y ω - η *
            mpeG m h p w z (fun i => if i < M + 1 then S.D (k + i) ω else 0) (Y ω))) :=
          ⟨_, rfl⟩
        have hY'm : Measurable[S.𝓕 (k + (M + 1))] Y' := by
          rw [hY']
          have htr : Measurable[S.𝓕 (k + (M + 1))]
              (fun ω => fun i => if i < M + 1 then S.D (k + i) ω else 0) := by
            refine mpe_meas_pi _ _ (fun i => ?_)
            by_cases hi : i < M + 1
            · simp only [hi, if_true]
              exact (S.meas (k + i)).mono (S.𝓕.mono (by omega)) le_rfl
            · simp only [hi, if_false]
              exact measurable_const
          have hYk : Measurable[S.𝓕 (k + (M + 1))] Y := hY.mono (S.𝓕.mono (by omega)) le_rfl
          exact measurable_const.max (measurable_const.min (hYk.sub (measurable_const.mul
            ((mpe_G_meas m hm h p w z).comp (htr.prodMk hYk)))))
        have hY'b : ∀ ω, Y' ω ∈ Set.Icc ℓ z := fun ω => by
          rw [hY']; exact ⟨le_max_left _ _, max_le hℓz (min_le_left _ _)⟩
        have hB'm : MeasurableSet[S.𝓕 (k + (M + 1))] (B ∩ mpe_cycleEvent S z k (M + 1)) :=
          (S.𝓕.mono (by omega) _ hB).inter (mpe_E_succ_meas S z k M)
        have heq : ∀ ω ∈ B ∩ mpe_cycleEvent S z k (M + 1), s1 ω = Y' ω := by
          intro ω hω
          have hω2 : clearingLength (fun i => S.D i ω) z k = M + 1 := hω.2
          have hN : clearingLength (fun i => S.D (k + i) ω) z 0 = M + 1 :=
            (mpe_CL_shift (fun i => S.D i ω) z k).trans hω2
          rw [hs1, hY', hG]
          simp only
          rw [mpe_G_trunc m h p w z (fun i => S.D (k + i) ω) (M + 1) (by omega) hN]
        calc ∫⁻ ω in B ∩ mpe_cycleEvent S z k (M + 1), ENNReal.ofReal
              (mpeT m h p w ℓ z η φ a (fun i => S.D i ω) n
                (s1 ω, k + clearingLength (fun i => S.D i ω) z k)) ∂S.P
            = ∫⁻ ω in B ∩ mpe_cycleEvent S z k (M + 1), ENNReal.ofReal
              (mpeT m h p w ℓ z η φ a (fun i => S.D i ω) n (Y' ω, k + (M + 1))) ∂S.P := by
              refine setLIntegral_congr_fun (hBE _) (fun ω hω => ?_)
              have hω2 : clearingLength (fun i => S.D i ω) z k = M + 1 := hω.2
              rw [heq ω hω, hω2]
          _ ≤ ∫⁻ ω in B ∩ mpe_cycleEvent S z k (M + 1),
              ENNReal.ofReal ((Y' ω - a) ^ 2 + n * (η ^ 2 * Hc ^ 2)) ∂S.P :=
              ih (k + (M + 1)) _ Y' hB'm hY'm hY'b
          _ = ∫⁻ ω in B ∩ mpe_cycleEvent S z k (M + 1),
              ENNReal.ofReal ((s1 ω - a) ^ 2 + n * (η ^ 2 * Hc ^ 2)) ∂S.P := by
              refine setLIntegral_congr_fun (hBE _) (fun ω hω => ?_)
              rw [heq ω hω]
    -- Step 3: the first iteration in real integrals
    obtain ⟨Cφ, hCφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφc.continuousOn (s := Set.Icc ℓ z))
    have hφY : ∀ ω, |φ (Y ω)| ≤ Cφ := fun ω => by
      rw [← Real.norm_eq_abs]; exact hCφ _ (hYb ω)
    have hYa : ∀ ω, |Y ω - a| ≤ z - ℓ := fun ω => by
      obtain ⟨y1, y2⟩ := hYb ω; obtain ⟨a1, a2⟩ := ha
      rw [abs_le]; constructor <;> linarith
    have hs1a : ∀ ω, |s1 ω - a| ≤ z - ℓ := fun ω => by
      obtain ⟨y1, y2⟩ := hs1b ω; obtain ⟨a1, a2⟩ := ha
      rw [abs_le]; constructor <;> linarith
    have hη2 : 0 ≤ 2 * η := by linarith
    have iA : Integrable (fun ω => 2 * η * (φ (Y ω) - φ a)) S.P := by
      refine mpe_intB S.P _ hAm (2 * η * (Cφ + |φ a|)) (fun ω => ?_)
      rw [abs_mul, abs_of_nonneg hη2]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hφY ω) le_rfl)) hη2
    have iE : Integrable (fun ω => φ (Y ω) - φ a) S.P := by
      refine mpe_intB S.P _ ((hφc.measurable.comp hYm).sub measurable_const) (Cφ + |φ a|)
        (fun ω => ?_)
      exact (abs_sub _ _).trans (add_le_add (hφY ω) le_rfl)
    have iB : Integrable (fun ω => (s1 ω - a) ^ 2 + n * (η ^ 2 * Hc ^ 2)) S.P := by
      refine mpe_intB S.P _ (((hs1m.sub measurable_const).pow_const 2).add measurable_const)
        ((z - ℓ) ^ 2 + |(n : ℝ) * (η ^ 2 * Hc ^ 2)|) (fun ω => ?_)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hs1a ω) 2
    have iC : Integrable (fun ω => (Y ω - a) ^ 2 + ((n + 1 : ℕ) : ℝ) * (η ^ 2 * Hc ^ 2)) S.P := by
      refine mpe_intB S.P _ (((hYm.sub measurable_const).pow_const 2).add measurable_const)
        ((z - ℓ) ^ 2 + |((n + 1 : ℕ) : ℝ) * (η ^ 2 * Hc ^ 2)|) (fun ω => ?_)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hYa ω) 2
    have iD : Integrable (fun ω => G ω * (Y ω - a)) S.P := by
      refine mpe_intB S.P _ (hGm.mul (hYm.sub measurable_const)) (Hc * (z - ℓ)) (fun ω => ?_)
      rw [abs_mul]
      exact mul_le_mul (hGb' ω) (hYa ω) (abs_nonneg _) ((abs_nonneg _).trans (hGb' ω))
    have hcm : Measurable (fun y => ∫ x, mpeG m h p w z x y ∂ν) :=
      (mpe_G_meas m hm h p w z).stronglyMeasurable.integral_prod_left'.measurable
    have hcb : ∀ y, |∫ x, mpeG m h p w z x y ∂ν| ≤ Hc := by
      intro y
      have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => mpeG m h p w z x y)
        (C := Hc) (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact hGb x y))
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
      exact this
    have iF : Integrable (fun ω => (∫ x, mpeG m h p w z x (Y ω) ∂ν) * (Y ω - a)) S.P := by
      refine mpe_intB S.P _ ((hcm.comp hYm).mul (hYm.sub measurable_const)) (Hc * (z - ℓ))
        (fun ω => ?_)
      rw [abs_mul]
      exact mul_le_mul (hcb _) (hYa ω) (abs_nonneg _) ((abs_nonneg _).trans (hcb 0))
    have hcond : ∫ ω in B, (φ (Y ω) - φ a) ∂S.P ≤ ∫ ω in B, G ω * (Y ω - a) ∂S.P := by
      have e : ∫ ω in B, G ω * (Y ω - a) ∂S.P =
          ∫ ω in B, (∫ x, mpeG m h p w z x (Y ω) ∂ν) * (Y ω - a) ∂S.P := by
        rw [hG]
        exact mpe_cond S k B hB Y hY ℓ z a hYb (mpeG m h p w z) (mpe_G_meas m hm h p w z) Hc hGb
      rw [e]
      exact setIntegral_mono (s := B) iE.integrableOn iF.integrableOn (fun ω => hsub (Y ω) (hYb ω))
    have hreal : ∫ ω in B, 2 * η * (φ (Y ω) - φ a) ∂S.P +
        ∫ ω in B, ((s1 ω - a) ^ 2 + n * (η ^ 2 * Hc ^ 2)) ∂S.P ≤
        ∫ ω in B, ((Y ω - a) ^ 2 + ((n + 1 : ℕ) : ℝ) * (η ^ 2 * Hc ^ 2)) ∂S.P := by
      have hpt : ∀ ω, (s1 ω - a) ^ 2 + n * (η ^ 2 * Hc ^ 2) ≤
          ((Y ω - a) ^ 2 + ((n + 1 : ℕ) : ℝ) * (η ^ 2 * Hc ^ 2)) - 2 * η * (G ω * (Y ω - a)) := by
        intro ω
        have hp := mpe_proj_sq ℓ z a (Y ω - η * G ω) ha hℓz
        have hGsq : G ω ^ 2 ≤ Hc ^ 2 := by
          have h0 := hGb' ω
          have h00 : 0 ≤ Hc := (abs_nonneg _).trans h0
          rw [← sq_abs (G ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) h0 2
        have hηG := mul_le_mul_of_nonneg_left hGsq (sq_nonneg η)
        have e1 : (Y ω - η * G ω - a) ^ 2 =
            (Y ω - a) ^ 2 - 2 * η * (G ω * (Y ω - a)) + η ^ 2 * G ω ^ 2 := by ring
        have e2 : s1 ω = max ℓ (min z (Y ω - η * G ω)) := by rw [hs1]
        rw [e2]
        push_cast
        nlinarith
      have iG : IntegrableOn (fun ω => (Y ω - a) ^ 2 + ((n + 1 : ℕ) : ℝ) * (η ^ 2 * Hc ^ 2) -
          2 * η * (G ω * (Y ω - a))) B S.P := (iC.sub (iD.const_mul (2 * η))).integrableOn
      have i1 := setIntegral_mono (s := B) iB.integrableOn iG hpt
      have e3 : ∫ ω in B, ((Y ω - a) ^ 2 + ((n + 1 : ℕ) : ℝ) * (η ^ 2 * Hc ^ 2) -
          2 * η * (G ω * (Y ω - a))) ∂S.P =
          ∫ ω in B, ((Y ω - a) ^ 2 + ((n + 1 : ℕ) : ℝ) * (η ^ 2 * Hc ^ 2)) ∂S.P -
            2 * η * ∫ ω in B, G ω * (Y ω - a) ∂S.P := by
        rw [integral_sub iC.integrableOn (iD.const_mul (2 * η)).integrableOn, integral_const_mul]
      rw [e3] at i1
      have e4 : ∫ ω in B, 2 * η * (φ (Y ω) - φ a) ∂S.P = 2 * η * ∫ ω in B, (φ (Y ω) - φ a) ∂S.P :=
        integral_const_mul _ _
      rw [e4]
      have := mul_le_mul_of_nonneg_left hcond hη2
      linarith
    have nA : ∀ ω, 0 ≤ 2 * η * (φ (Y ω) - φ a) := fun ω =>
      mul_nonneg hη2 (sub_nonneg.2 (hmin _ (hYb ω)))
    have nB : ∀ ω, 0 ≤ (s1 ω - a) ^ 2 + n * (η ^ 2 * Hc ^ 2) := fun ω => by positivity
    have nC : ∀ ω, 0 ≤ (Y ω - a) ^ 2 + ((n + 1 : ℕ) : ℝ) * (η ^ 2 * Hc ^ 2) := fun ω => by
      positivity
    calc ∫⁻ ω in B, ENNReal.ofReal
          (mpeT m h p w ℓ z η φ a (fun i => S.D i ω) (n + 1) (Y ω, k)) ∂S.P
        ≤ ∫⁻ ω in B, ENNReal.ofReal (2 * η * (φ (Y ω) - φ a)) ∂S.P +
          ∫⁻ ω in B, ENNReal.ofReal ((s1 ω - a) ^ 2 + n * (η ^ 2 * Hc ^ 2)) ∂S.P :=
          h1.trans (add_le_add le_rfl h2)
      _ = ENNReal.ofReal (∫ ω in B, 2 * η * (φ (Y ω) - φ a) ∂S.P) +
          ENNReal.ofReal (∫ ω in B, ((s1 ω - a) ^ 2 + n * (η ^ 2 * Hc ^ 2)) ∂S.P) := by
          rw [ofReal_integral_eq_lintegral_ofReal iA.integrableOn (ae_of_all _ nA),
            ofReal_integral_eq_lintegral_ofReal iB.integrableOn (ae_of_all _ nB)]
      _ = ENNReal.ofReal (∫ ω in B, 2 * η * (φ (Y ω) - φ a) ∂S.P +
          ∫ ω in B, ((s1 ω - a) ^ 2 + n * (η ^ 2 * Hc ^ 2)) ∂S.P) :=
          (ENNReal.ofReal_add (setIntegral_nonneg hBm (fun ω _ => nA ω))
            (setIntegral_nonneg hBm (fun ω _ => nB ω))).symm
      _ ≤ ENNReal.ofReal (∫ ω in B, ((Y ω - a) ^ 2 + ((n + 1 : ℕ) : ℝ) * (η ^ 2 * Hc ^ 2)) ∂S.P) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ∫⁻ ω in B, ENNReal.ofReal ((Y ω - a) ^ 2 + ((n + 1 : ℕ) : ℝ) * (η ^ 2 * Hc ^ 2)) ∂S.P :=
          ofReal_integral_eq_lintegral_ofReal iC.integrableOn (ae_of_all _ nC)

end main

/-! ## Constant targets on any environment -/


/-- Every bucket of the pre-order stock is nonnegative. -/
lemma mpe_preInv_nonneg (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, 0 ≤ preInv m d y t k := by
  intro t
  induction t with
  | zero => intro k; simp [preInv]
  | succ t ih =>
    intro k
    simp only [preInv, ageStock]
    split_ifs
    · unfold leftover
      refine le_min ?_ (le_max_left _ _)
      unfold postOrder
      split_ifs
      · exact add_nonneg (ih _) (le_max_left _ _)
      · exact ih _
    · exact le_rfl

theorem mpe_postOrder_neg (m : ℕ) (x : ℕ → ℝ) (hx : 0 ≤ ∑ j ∈ Finset.range m, x j) (c : ℝ)
    (hc : c ≤ 0) : postOrder m x c = postOrder m x 0 := by
  funext k
  unfold postOrder
  split_ifs
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  · rfl

theorem mpe_preInv_neg (m : ℕ) (d : ℕ → ℝ) (c : ℝ) (hc : c ≤ 0) :
    ∀ t, preInv m d (fun _ => c) t = preInv m d (fun _ => 0) t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [preInv]
    rw [ih, mpe_postOrder_neg m _
      (Finset.sum_nonneg (fun j _ => mpe_preInv_nonneg m d (fun _ => 0) t j)) c hc]

/-- A negative constant target never orders, like the target `0`. -/
theorem mpe_avg_neg {μ : Measure ℝ} (S' : DemandEnv μ) (m : ℕ) (h p w c : ℝ) (hc : c ≤ 0) :
    avgCost S' m h p w (fun _ _ => c) = avgCost S' m h p w (fun _ _ => 0) := by
  have hpc : ∀ d : ℕ → ℝ, ∀ t, periodCost m h p w d (fun _ => c) t =
      periodCost m h p w d (fun _ => 0) t := by
    intro d t
    have hpo : postInv m d (fun _ => c) t = postInv m d (fun _ => 0) t := by
      unfold postInv
      rw [mpe_preInv_neg m d c hc t, mpe_postOrder_neg m _
        (Finset.sum_nonneg (fun j _ => mpe_preInv_nonneg m d (fun _ => 0) t j)) c hc]
    unfold periodCost stockAfterOrder expiry
    rw [hpo]
  unfold avgCost
  simp only [hpc]

theorem mpe_E_env {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (m : ℕ)
    (hm : 1 ≤ m) (n : ℕ) (σ : ℝ) :
    ∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P =
      ∫ x, packing m n (fun k => if hk : k < n then x ⟨k, hk⟩ else 0) (fun _ => σ)
        ∂(Measure.pi (fun _ : Fin n => μ)) := by
  have hV : Measurable (fun ω (i : Fin n) => S.D (0 + i) ω) :=
    measurable_pi_lambda _ (fun i => mpe_D_meas S _)
  have hFm : Measurable (fun x : Fin n → ℝ =>
      packing m n (fun k => if hk : k < n then x ⟨k, hk⟩ else 0) (fun _ => σ)) :=
    mpe_packing_meas2 m hm (fun k (x : Fin n → ℝ) => if hk : k < n then x ⟨k, hk⟩ else 0)
      (fun _ => σ) measurable_const n (fun k _ => by
        by_cases hk : k < n
        · simp only [hk, dite_true]; exact measurable_pi_apply _
        · simp only [hk, dite_false]; exact measurable_const)
  rw [← mpe_law_block S 0 n, integral_map hV.aemeasurable hFm.aestronglyMeasurable]
  congr 1
  funext ω
  apply mpe_packing_congr
  intro k hk
  rw [dif_pos hk]
  simp

/-- The long-run cost of a nonnegative constant target is the same on every environment. -/
theorem mpe_avg_const {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S S' : DemandEnv μ) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ)))
    (c : ℝ) (hc : 0 ≤ c) :
    avgCost S' m h p w (fun _ _ => c) = ENNReal.ofReal (mismatch μ h p c + w * W c) := by
  obtain ⟨W', hW'lim, hW'eq⟩ := base_stock_average_cost μ hμ hint m hm h p w hh hp hw S' c hc
  have e : W' = W c := by
    refine tendsto_nhds_unique ?_ (hW c hc)
    refine hW'lim.congr (fun n => ?_)
    rw [mpe_E_env S' m hm n c, mpe_E_env S m hm n c]
  rw [hW'eq, e]

/-- A lower bound on `C_1`: every one-value menu is a constant target. -/
theorem mpe_menu_ge (μ : Measure ℝ) (m : ℕ) (h p w : ℝ) (v : ℝ≥0∞)
    (hv : ∀ (S' : DemandEnv μ) (c : ℝ), v ≤ avgCost S' m h p w (fun _ _ => c)) :
    v ≤ menuCost μ m h p w 1 := by
  unfold menuCost
  refine le_iInf (fun S' => le_iInf (fun T => le_iInf (fun hT => le_iInf (fun π =>
    le_iInf (fun hπ => ?_)))))
  obtain ⟨ω0⟩ := nonempty_of_isProbabilityMeasure S'.P
  have hy : π.y = fun _ _ => π.y 0 ω0 := by
    funext t ω
    exact Finset.card_le_one.1 hT _ (hπ t ω) _ (hπ 0 ω0)
  rw [hy]
  exact hv S' _

/-- `g` is convex. -/
lemma mpe_mis_convex (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) :
    ConvexOn ℝ Set.univ (fun s => mismatch μ h p s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  unfold mismatch
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((mpe_int_mis μ hint h p x).const_mul a)
      ((mpe_int_mis μ hint h p y).const_mul b)]
  refine integral_mono (mpe_int_mis μ hint h p _)
    (((mpe_int_mis μ hint h p x).const_mul a).add ((mpe_int_mis μ hint h p y).const_mul b))
    (fun ξ => ?_)
  have e1 : max 0 (a * x + b * y - ξ) ≤ a * max 0 (x - ξ) + b * max 0 (y - ξ) := by
    have k1 := mul_le_mul_of_nonneg_left (le_max_right 0 (x - ξ)) ha
    have k2 := mul_le_mul_of_nonneg_left (le_max_right 0 (y - ξ)) hb
    have k3 := mul_nonneg ha (le_max_left 0 (x - ξ))
    have k4 := mul_nonneg hb (le_max_left 0 (y - ξ))
    have hb' : b = 1 - a := by linarith
    subst hb'
    exact max_le (by linarith) (by nlinarith)
  have e2 : max 0 (ξ - (a * x + b * y)) ≤ a * max 0 (ξ - x) + b * max 0 (ξ - y) := by
    have k1 := mul_le_mul_of_nonneg_left (le_max_right 0 (ξ - x)) ha
    have k2 := mul_le_mul_of_nonneg_left (le_max_right 0 (ξ - y)) hb
    have k3 := mul_nonneg ha (le_max_left 0 (ξ - x))
    have k4 := mul_nonneg hb (le_max_left 0 (ξ - y))
    have hb' : b = 1 - a := by linarith
    subst hb'
    exact max_le (by linarith) (by nlinarith)
  have f1 := mul_le_mul_of_nonneg_left e1 hh
  have f2 := mul_le_mul_of_nonneg_left e2 hp
  simp only
  nlinarith

/-- `ℓ = F⁻¹(p / (p + h + w)) ≥ 0` and `P(D < ℓ) ≤ p / (p + h + w)`. -/
theorem mpe_calibLow (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) :
    0 ≤ calibLow μ h p w ∧ (μ (Set.Iio (calibLow μ h p w))).toReal ≤ p / (p + h + w) := by
  have hA : 0 < p / (p + h + w) := div_pos hp (by linarith)
  have hset : ∀ y ∈ {y : ℝ | p / (p + h + w) ≤ (μ (Set.Iic y)).toReal}, 0 ≤ y := by
    intro y hy
    by_contra hneg
    push Not at hneg
    have h0 : μ (Set.Iic y) = 0 :=
      le_antisymm ((measure_mono (Set.Iic_subset_Iio.2 hneg)).trans hμ.le) zero_le
    have : p / (p + h + w) ≤ 0 := by
      have := hy; simp only [Set.mem_ofPred_eq, h0, ENNReal.toReal_zero] at this; exact this
    linarith
  have hℓ0 : 0 ≤ calibLow μ h p w := Real.sInf_nonneg hset
  refine ⟨hℓ0, ?_⟩
  have hbdd : BddBelow {y : ℝ | p / (p + h + w) ≤ (μ (Set.Iic y)).toReal} := ⟨0, hset⟩
  have hlow : ∀ y, y < calibLow μ h p w → μ (Set.Iic y) ≤ ENNReal.ofReal (p / (p + h + w)) := by
    intro y hy
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Iic y))]
    apply ENNReal.ofReal_le_ofReal
    by_contra hcon
    have hmem : y ∈ {y : ℝ | p / (p + h + w) ≤ (μ (Set.Iic y)).toReal} := (not_le.1 hcon).le
    have := csInf_le hbdd hmem
    unfold calibLow lowerQuantile at hy
    linarith
  have hIio : μ (Set.Iio (calibLow μ h p w)) ≤ ENNReal.ofReal (p / (p + h + w)) := by
    have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have hU : Set.Iio (calibLow μ h p w)
        = ⋃ n : ℕ, Set.Iic (calibLow μ h p w - 1 / ((n : ℝ) + 1)) := by
      ext y
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        linarith [hpos n]
    have hmono : Monotone (fun n : ℕ => Set.Iic (calibLow μ h p w - 1 / ((n : ℝ) + 1))) := by
      intro a b hab
      apply Set.Iic_subset_Iic.2
      have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by
        have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        linarith
      have : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hab'
      linarith
    rw [hU, hmono.measure_iUnion]
    exact iSup_le fun n => hlow _ (by linarith [hpos n])
  exact ENNReal.toReal_le_of_le_ofReal hA.le hIio

/-- Real-number core of the final bound. -/
theorem mpe_real_final (L Hc η N a ℓ : ℝ) (hL : 0 < L) (hH : 0 < Hc) (hN : 1 ≤ N)
    (hη : η = L / (Hc * Real.sqrt N)) (ha : (ℓ - a) ^ 2 ≤ L ^ 2) :
    (2 * η * N)⁻¹ * ((ℓ - a) ^ 2 + N * (η ^ 2 * Hc ^ 2)) ≤ L * Hc / Real.sqrt N := by
  have hr : 0 < Real.sqrt N := Real.sqrt_pos.2 (by linarith)
  have hr2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  have hηpos : 0 < η := by rw [hη]; positivity
  have hNpos : 0 < N := by linarith
  have e : (2 * η * N)⁻¹ * (L ^ 2 + N * (η ^ 2 * Hc ^ 2)) = L * Hc / Real.sqrt N := by
    rw [hη]
    obtain ⟨r, hr_def⟩ : ∃ r, r = Real.sqrt N := ⟨_, rfl⟩
    rw [← hr_def] at hr hr2 ⊢
    rw [← hr2]
    field_simp
    ring
  rw [← e]
  apply mul_le_mul_of_nonneg_left (by linarith)
  positivity

/-! ## The main case `ℓ < z` and the proof of the item -/

theorem mpe_core {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m)
    (h p w ℓ z Hc : ℝ) (N : ℕ) (hN : 1 ≤ N) (hℓz : ℓ < z) (hH : 0 < Hc) (φ : ℝ → ℝ)
    (hφc : Continuous φ) (hφcv : ConvexOn ℝ (Set.Icc ℓ z) φ) (a : ℝ) (ha : a ∈ Set.Icc ℓ z)
    (hmin : ∀ y ∈ Set.Icc ℓ z, φ a ≤ φ y) (hGb : ∀ x y, |mpeG m h p w z x y| ≤ Hc)
    (hsub : ∀ y ∈ Set.Icc ℓ z, φ y - φ a ≤
      (∫ x, mpeG m h p w z x y ∂(Measure.infinitePi (fun _ : ℕ => μ))) * (y - a))
    (hq : μ (Set.Iio z) < 1)
    (hC : ∀ σ ∈ Set.Icc ℓ z, avgCost S m h p w (fun _ _ => σ) = ENNReal.ofReal (φ σ)) :
    ∫⁻ ω, avgCost S m h p w (fun _ _ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
        (markState m h p w ℓ z ((z - ℓ) / (Hc * Real.sqrt N)) (fun i => S.D i ω) j).1) ∂S.P
      ≤ ENNReal.ofReal (φ a) + ENNReal.ofReal ((z - ℓ) * Hc / Real.sqrt N) := by
  obtain ⟨η, hη⟩ : ∃ η, η = (z - ℓ) / (Hc * Real.sqrt N) := ⟨_, rfl⟩
  rw [← hη]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hηpos : 0 < η := by
    rw [hη]; exact div_pos (by linarith) (mul_pos hH (Real.sqrt_pos.2 hNpos))
  have hpt : ∀ ω, avgCost S m h p w (fun _ _ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
        (markState m h p w ℓ z η (fun i => S.D i ω) j).1) ≤
      ENNReal.ofReal (φ a) + ENNReal.ofReal ((2 * η * N)⁻¹) *
        ENNReal.ofReal (mpeT m h p w ℓ z η φ a (fun i => S.D i ω) N (ℓ, 0)) := by
    intro ω
    have hmem : ∀ j ∈ Finset.range N,
        ((mpeIter m h p w ℓ z η (fun i => S.D i ω))^[j] (ℓ, 0)).1 ∈ Set.Icc ℓ z :=
      fun j _ => mpe_iter_mem m h p w ℓ z η hℓz.le _ j (ℓ, 0) ⟨le_rfl, hℓz.le⟩
    have hw0 : ∀ j ∈ Finset.range N, (0 : ℝ) ≤ (N : ℝ)⁻¹ := fun _ _ => by positivity
    have hw1 : ∑ j ∈ Finset.range N, (N : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hNpos.ne']
    have hŝ : (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
        (markState m h p w ℓ z η (fun i => S.D i ω) j).1 =
        ∑ j ∈ Finset.range N,
          (N : ℝ)⁻¹ • ((mpeIter m h p w ℓ z η (fun i => S.D i ω))^[j] (ℓ, 0)).1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mpe_markState_eq, smul_eq_mul]
    have hmemŝ := (convex_Icc ℓ z).sum_mem hw0 hw1 hmem
    have hjen := hφcv.map_sum_le hw0 hw1 hmem
    rw [hŝ, hC _ hmemŝ]
    have hT : ∑ j ∈ Finset.range N,
        (N : ℝ)⁻¹ • φ ((mpeIter m h p w ℓ z η (fun i => S.D i ω))^[j] (ℓ, 0)).1 ≤
        φ a + (2 * η * N)⁻¹ * mpeT m h p w ℓ z η φ a (fun i => S.D i ω) N (ℓ, 0) := by
      unfold mpeT
      simp only [smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      set Sφ := ∑ j ∈ Finset.range N,
        φ ((mpeIter m h p w ℓ z η (fun i => S.D i ω))^[j] (ℓ, 0)).1
      set sq := (((mpeIter m h p w ℓ z η (fun i => S.D i ω))^[N] (ℓ, 0)).1 - a) ^ 2
      have hsq : 0 ≤ sq := sq_nonneg _
      have e : (2 * η * N)⁻¹ * (2 * η * (Sφ - N * φ a) + sq) =
          (N : ℝ)⁻¹ * Sφ - φ a + (2 * η * N)⁻¹ * sq := by
        first
        | (field_simp; ring)
        | field_simp
      rw [e]
      have : 0 ≤ (2 * η * N)⁻¹ * sq := mul_nonneg (by positivity) hsq
      linarith
    calc ENNReal.ofReal (φ (∑ j ∈ Finset.range N,
          (N : ℝ)⁻¹ • ((mpeIter m h p w ℓ z η (fun i => S.D i ω))^[j] (ℓ, 0)).1))
        ≤ ENNReal.ofReal (φ a + (2 * η * N)⁻¹ *
            mpeT m h p w ℓ z η φ a (fun i => S.D i ω) N (ℓ, 0)) :=
          ENNReal.ofReal_le_ofReal (hjen.trans hT)
      _ ≤ ENNReal.ofReal (φ a) + ENNReal.ofReal ((2 * η * N)⁻¹ *
            mpeT m h p w ℓ z η φ a (fun i => S.D i ω) N (ℓ, 0)) := ENNReal.ofReal_add_le
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]
  have hmain := mpe_main S m hm h p w ℓ z η a Hc φ hφc hℓz.le hηpos.le ha hmin hGb hsub hq N 0
    Set.univ (fun _ => ℓ) MeasurableSet.univ measurable_const (fun _ => ⟨le_rfl, hℓz.le⟩)
  simp only [Measure.restrict_univ, lintegral_const, measure_univ, mul_one] at hmain
  calc ∫⁻ ω, avgCost S m h p w (fun _ _ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
          (markState m h p w ℓ z η (fun i => S.D i ω) j).1) ∂S.P
      ≤ ∫⁻ ω, (ENNReal.ofReal (φ a) + ENNReal.ofReal ((2 * η * N)⁻¹) *
          ENNReal.ofReal (mpeT m h p w ℓ z η φ a (fun i => S.D i ω) N (ℓ, 0))) ∂S.P :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (φ a) + ENNReal.ofReal ((2 * η * N)⁻¹) *
          ∫⁻ ω, ENNReal.ofReal (mpeT m h p w ℓ z η φ a (fun i => S.D i ω) N (ℓ, 0)) ∂S.P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (φ a) + ENNReal.ofReal ((2 * η * N)⁻¹) *
          ENNReal.ofReal ((ℓ - a) ^ 2 + N * (η ^ 2 * Hc ^ 2)) := by gcongr
    _ = ENNReal.ofReal (φ a) +
          ENNReal.ofReal ((2 * η * N)⁻¹ * ((ℓ - a) ^ 2 + N * (η ^ 2 * Hc ^ 2))) := by
        rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (φ a) + ENNReal.ofReal ((z - ℓ) * Hc / Real.sqrt N) := by
        gcongr
        refine mpe_real_final (z - ℓ) Hc η N a ℓ (by linarith) hH (by exact_mod_cast hN) hη ?_
        obtain ⟨a1, a2⟩ := ha
        nlinarith

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (S : DemandEnv μ) :
    ∫⁻ ω, avgCost S m h p w (fun _ _ => markStock μ m h p w x (fun i => S.D i ω)) ∂S.P
      ≤ menuCost μ m h p w 1 +
          ENNReal.ofReal (max 0 (nvTarget μ h p - calibLow μ h p w) * markBound h p w /
            Real.sqrt (markIterations h p w x)) := by
  -- the newsvendor target, the left end, and the number of iterations
  have hz0 : 0 ≤ nvTarget μ h p := Real.sInf_nonneg (fun y hy => hy.1)
  obtain ⟨hℓ0, hℓIio⟩ := mpe_calibLow μ hμ h p w hh hp hw
  have hqr : (μ (Set.Iio (nvTarget μ h p))).toReal < 1 :=
    (mpe_Iio_le μ hμ h p hh hp).trans_lt (by rw [div_lt_one (by linarith)]; linarith)
  have hq : μ (Set.Iio (nvTarget μ h p)) < 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_lt_one.2 hqr
  have hH0 : 0 < markBound h p w := lt_of_lt_of_le hp (le_max_left _ _)
  have hN : 1 ≤ markIterations h p w x := by
    unfold markIterations
    apply Nat.one_le_iff_ne_zero.2
    intro h0
    rw [Nat.ceil_eq_zero] at h0
    have hγ : 0 < 1 / (1 - x) - 1 := by
      rw [sub_pos, lt_div_iff₀ (by linarith)]; linarith
    have : 0 < (markBound h p w * (p + h + w) / (h * p * (1 / (1 - x) - 1))) ^ 2 := by
      have : 0 < markBound h p w * (p + h + w) / (h * p * (1 / (1 - x) - 1)) :=
        div_pos (mul_pos hH0 (by linarith)) (mul_pos (mul_pos hh hp) hγ)
      positivity
    linarith
  -- the expiry rate `W`
  have hbsac : ∀ σ : ℝ, 0 ≤ σ → ∃ W : ℝ, Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 W) ∧
      avgCost S m h p w (fun _ _ => σ) = ENNReal.ofReal (mismatch μ h p σ + w * W) :=
    fun σ hσ => base_stock_average_cost μ hμ hint m hm h p w hh hp hw S σ hσ
  choose W0 hW0 using hbsac
  obtain ⟨Wf, hWf⟩ : ∃ Wf : ℝ → ℝ,
      Wf = fun σ => if hσ : 0 ≤ σ then W0 σ hσ else W0 0 le_rfl := ⟨_, rfl⟩
  have hWfe : ∀ σ (hσ : 0 ≤ σ), Wf σ = W0 σ hσ := fun σ hσ => by
    rw [hWf]; simp only [dif_pos hσ]
  have hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (Wf σ)) :=
    fun σ hσ => by rw [hWfe σ hσ]; exact (hW0 σ hσ).1
  obtain ⟨hWmono, hWcv, hWlip⟩ := expiry_rate_shape μ hμ hint m hm S Wf hW
  -- the cost `φ` of a constant target
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun σ => mismatch μ h p σ + w * Wf (max σ 0) := ⟨_, rfl⟩
  have hφe : ∀ σ, 0 ≤ σ → φ σ = mismatch μ h p σ + w * Wf σ := fun σ hσ => by
    rw [hφ]; simp only [max_eq_left hσ]
  have hC : ∀ (S' : DemandEnv μ) σ, 0 ≤ σ →
      avgCost S' m h p w (fun _ _ => σ) = ENNReal.ofReal (φ σ) := fun S' σ hσ => by
    rw [hφe σ hσ]; exact mpe_avg_const hμ hint m hm h p w hh hp hw S S' Wf hW σ hσ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hWabs : ∀ s t, 0 ≤ s → 0 ≤ t → |Wf s - Wf t| ≤ |s - t| := by
    intro s t hs ht
    rw [abs_le]
    rcases le_total s t with hst | hst
    · have h1 := hWlip s t hs hst
      have h2 := hWmono hs ht hst
      have h3 : (t - s) / m ≤ t - s := div_le_self (by linarith) hm1
      have h4 : t - s ≤ |s - t| := by rw [abs_sub_comm]; exact le_abs_self _
      constructor <;> linarith
    · have h1 := hWlip t s ht hst
      have h2 := hWmono ht hs hst
      have h3 : (s - t) / m ≤ s - t := div_le_self (by linarith) hm1
      have h4 : s - t ≤ |s - t| := le_abs_self _
      constructor <;> linarith
  have hφc : Continuous φ := by
    rw [hφ]
    refine (mpe_mis_cont μ hint h p hh.le hp.le).add (continuous_const.mul ?_)
    refine (LipschitzWith.of_dist_le' (K := 1) (fun s t => ?_)).continuous
    simp only [Real.dist_eq]
    have h1 := hWabs (max s 0) (max t 0) (le_max_right _ _) (le_max_right _ _)
    have h2 := abs_max_sub_max_le_abs s t 0
    linarith
  have hφcv : ∀ lo, 0 ≤ lo → ConvexOn ℝ (Set.Icc lo (nvTarget μ h p)) φ := by
    intro lo hlo
    have hsub : Set.Icc lo (nvTarget μ h p) ⊆ Set.Ici 0 := fun y hy => le_trans hlo hy.1
    refine (((mpe_mis_convex μ hint h p hh.le hp.le).subset (Set.subset_univ _)
      (convex_Icc _ _)).add (ConvexOn.smul hw (hWcv.subset hsub (convex_Icc _ _)))).congr ?_
    intro y hy
    simp only [Pi.add_apply, smul_eq_mul]
    rw [hφe y (hsub hy)]
  -- a best constant target in `[min ℓ z, z]`
  have hlo0 : 0 ≤ min (calibLow μ h p w) (nvTarget μ h p) := le_min hℓ0 hz0
  obtain ⟨a, ha, hamin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.2 (min_le_right (calibLow μ h p w) (nvTarget μ h p))) hφc.continuousOn
  have hφge : ∀ c, 0 ≤ c → φ a ≤ φ c := by
    intro c hc
    rcases le_total (nvTarget μ h p) c with hzc | hcz
    · have h1 : φ a ≤ φ (nvTarget μ h p) := hamin ⟨min_le_right _ _, le_rfl⟩
      have h2 : mismatch μ h p (nvTarget μ h p) ≤ mismatch μ h p c := by
        have := mpe_mis_min μ hint h p hh hp c
        rwa [min_eq_right hzc] at this
      have h3 : Wf (nvTarget μ h p) ≤ Wf c := hWmono hz0 hc hzc
      rw [hφe c hc]
      rw [hφe _ hz0] at h1
      nlinarith [mul_le_mul_of_nonneg_left h3 hw]
    · rcases le_total (min (calibLow μ h p w) (nvTarget μ h p)) c with hloc | hclo
      · exact hamin ⟨hloc, hcz⟩
      · have h1 : φ a ≤ φ (min (calibLow μ h p w) (nvTarget μ h p)) :=
          hamin ⟨le_rfl, min_le_right _ _⟩
        have hg := mpe_g_left μ hint h p hh.le hp.le _ c hclo
        have hWc := mpe_W_count S hμ m hm Wf hW c _ hc hclo
        have hIio : (μ (Set.Iio (min (calibLow μ h p w) (nvTarget μ h p)))).toReal ≤
            p / (p + h + w) :=
          (ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono (Set.Iio_subset_Iio (min_le_left _ _)))).trans hℓIio
        have hk : (p + h + w) * (μ (Set.Iio (min (calibLow μ h p w) (nvTarget μ h p)))).toReal
            ≤ p := by
          have := mul_le_mul_of_nonneg_left hIio (by linarith : (0 : ℝ) ≤ p + h + w)
          rwa [mul_div_cancel₀ _ (by linarith : (p + h + w) ≠ 0)] at this
        have hφlo : φ (min (calibLow μ h p w) (nvTarget μ h p)) ≤ φ c := by
          rw [hφe _ hlo0, hφe c hc]
          have hd : 0 ≤ min (calibLow μ h p w) (nvTarget μ h p) - c := by linarith
          have := mul_le_mul_of_nonneg_left hWc hw
          nlinarith [mul_nonneg hd (by linarith : (0 : ℝ) ≤
            p - (p + h + w) * (μ (Set.Iio (min (calibLow μ h p w) (nvTarget μ h p)))).toReal)]
        linarith
  -- `C_1` is at least the cost of the best constant target
  have hmenu : ENNReal.ofReal (φ a) ≤ menuCost μ m h p w 1 := by
    refine mpe_menu_ge μ m h p w _ (fun S' c => ?_)
    rcases le_total 0 c with hc | hc
    · rw [hC S' c hc]; exact ENNReal.ofReal_le_ofReal (hφge c hc)
    · rw [mpe_avg_neg S' m h p w c hc, hC S' 0 le_rfl]
      exact ENNReal.ofReal_le_ofReal (hφge 0 le_rfl)
  by_cases hzℓ : nvTarget μ h p ≤ calibLow μ h p w
  · -- the procedure returns `z`, which is then a best constant target
    have hst : ∀ ω, markStock μ m h p w x (fun i => S.D i ω) = nvTarget μ h p := fun ω => by
      unfold markStock; rw [if_pos hzℓ]
    simp only [hst]
    have ha' : a = nvTarget μ h p := by
      rw [min_eq_right hzℓ] at ha
      exact le_antisymm ha.2 ha.1
    rw [lintegral_const, measure_univ, mul_one, hC S _ hz0, ← ha']
    exact le_add_right hmenu
  · push Not at hzℓ
    have hst : ∀ ω, markStock μ m h p w x (fun i => S.D i ω) =
        ((markIterations h p w x : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (markIterations h p w x),
          (markState m h p w (calibLow μ h p w) (nvTarget μ h p)
            ((nvTarget μ h p - calibLow μ h p w) /
              (markBound h p w * Real.sqrt (markIterations h p w x)))
            (fun i => S.D i ω) j).1 := fun ω => by
      unfold markStock; rw [if_neg (not_le.2 hzℓ)]
    simp only [hst]
    have hlo : min (calibLow μ h p w) (nvTarget μ h p) = calibLow μ h p w := min_eq_left hzℓ.le
    rw [hlo] at ha hamin
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ nvTarget μ h p - calibLow μ h p w)]
    refine (mpe_core S m hm h p w (calibLow μ h p w) (nvTarget μ h p) (markBound h p w)
      (markIterations h p w x) hN hzℓ hH0 φ hφc (hφcv _ hℓ0) a ha (fun y hy => hamin hy)
      (fun x y => mpe_G_bound m hm h p w _ hh hp hw x y) ?_ hq
      (fun σ hσ => hC S σ (hℓ0.trans hσ.1))).trans ?_
    · intro y hy
      have hy0 : 0 ≤ y := hℓ0.trans hy.1
      have ha0 : 0 ≤ a := hℓ0.trans ha.1
      rw [hφe y hy0, hφe a ha0]
      exact mpe_subgrad hμ hint m hm h p w hh hp hw S Wf hW _ hqr y a hy0 hy.2 ha0 ha.2
    · exact add_le_add hmenu le_rfl
