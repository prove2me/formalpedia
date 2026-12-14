-- Prove2me | solution 1 for PerishableInventory.fixed_target_necessary
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:55.370454+00:00
-- url     : https://prove2.me/submissions/fccf0c9e-4c10-41ad-86f4-7f259e82300a

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks
import Theorems.hex_db.hex_41.Thm_PerishableInventory_base_stock_average_cost
import Theorems.hex_86.hex_36.Thm_PerishableInventory_expiry_rate_shape
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion
import Theorems.hex_44.hex_c6.Thm_PerishableInventory_fifo_expiry_eq_packing
import Theorems.hex_43.hex_fe.Thm_PerishableInventory_newsvendor_target_optimal_iff

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! Lemma 3 (Necessary Conditions for an Optimal Fixed Target) of "A 1.543 Guarantee for
Base-Stock Policies in Perishable Inventory Systems".

Part 1. (a) `W` is convex and nondecreasing (`expiry_rate_shape`), so its right derivative `d`
exists; optimality gives `C(s) ≤ C(σ)` for `σ > s`, and dividing `g(s) - g(σ) ≤ w (W σ - W s)`
by `σ - s` gives `p - (p + h) F(s) ≤ w d`. (b) The policy that requests `s - u` on date `0` and
after every clearing demand, and `s` otherwise, has stock equal to its request, and its packing
is at most `P_n(s) - ∑ min(u, R₁)` over the cycle starts, plus `u` (split at clearing demands,
first-window recursion). Independence of the cycle start (known at its date) from the later
demands gives average cost at most `C(s) - α Ψ_s(u)`, so optimality forces `Ψ_s(u) ≤ 0`, and
letting `u → 0` gives `w P(R₁ > 0) ≤ p - (p + h) P(D < s)`. Finally `b(s) = P(R₁ > 0)`: the
forward expiry on date `t` is the reversed first-date expiry of the reversed block, the reversed
block has the same law, and it agrees with the cycle quantity once a clearing demand occurs.

Part 2. For continuous demand and `m ≥ 2`, `W'_+(s) ≤ E M₁(s)` (marks are right continuous in
the level), a mark without positive expiry is a tie, which pins `D₀` to a function of the later
demands (probability zero), and with positive probability `D₀ < c ≤ D_m` with small demands and
a clearing demand on date `m + 1`, where date `0` has positive expiry but no mark. So
`E M₁ < P(R₁ > 0) = b(s)`, contradicting the two conditions below `z*`. The rest follows from
Part 1, `C(s) ≥ C(z*)` above `z*`, negative targets acting as `0`, and Theorem 3
(`newsvendor_target_optimal_iff`). Helpers copied from verified proofs carry the prefix `l3_`. -/



/-! Helpers copied from verified proofs (marks_procedure_excess, newsvendor_cap), renamed to `l3_`. -/

/-! ## Recursion and marks (copied from the verified `reversed_store_joint_charge` proof) -/

/-- Packing over the periods `a, ..., a + n - 1` at the constant target `σ`. -/
noncomputable def l3Q (m : ℕ) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) : ℝ :=
  packing m n (fun i => d (a + i)) (fun _ => σ)

/-- Surplus of the window that starts at `a`. -/
noncomputable def l3W (m : ℕ) (d : ℕ → ℝ) (σ : ℝ) (a : ℕ) : ℝ :=
  σ - ∑ j ∈ Finset.range m, d (a + j)

theorem l3_Q_zero (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) (hn : n < m) :
    l3Q m d σ a n = 0 :=
  (packing_recursion m hm _).1 _ n hn

theorem l3_Q_last (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) (hn : m ≤ n) :
    l3Q m d σ a n =
      max (l3Q m d σ a (n - 1)) (l3Q m d σ a (n - m) + l3W m d σ (a + (n - m))) := by
  unfold l3Q
  rw [(packing_recursion m hm _).2.1 _ n hn]
  congr 2
  unfold windowSurplus l3W
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [add_assoc]

theorem l3_max_id (A B C D x y : ℝ) :
    max (max A (B + x)) (max C (D + x) + y) = max (max A (C + y)) (max B (D + y) + x) := by
  have h1 : max C (D + x) + y = max (C + y) (D + y + x) := by
    rw [← max_add_add_right, add_right_comm]
  have h2 : max B (D + y) + x = max (B + x) (D + y + x) := by
    rw [← max_add_add_right]
  rw [h1, h2, max_max_max_comm]

/-- First-window recursion: either the first window is skipped or it is taken. -/
theorem l3_Q_first (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) :
    ∀ n a, m ≤ n → l3Q m d σ a n =
      max (l3Q m d σ (a + 1) (n - 1)) (l3Q m d σ (a + m) (n - m) + l3W m d σ a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hn
  have hz := l3_Q_zero m hm d σ
  have hl := l3_Q_last m hm d σ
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
      exact l3_max_id _ _ _ _ _ _

theorem l3_telescope (f : ℕ → ℝ) (a k : ℕ) :
    ∑ j ∈ Finset.Ico a (a + k), (f j - f (j + 1)) = f a - f (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    ring

/-- `R_t(σ) = P_t(σ) - P_{t+1}(σ)` with `P_t` the packing over the periods `t, ..., L - 1`. -/
noncomputable def l3R (m L : ℕ) (d : ℕ → ℝ) (t : ℕ) (σ : ℝ) : ℝ :=
  l3Q m d σ t (L - t) - l3Q m d σ (t + 1) (L - (t + 1))

theorem l3_R_out (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (t : ℕ) (ht : L < t + m) (σ : ℝ) :
    l3R m L d t σ = 0 := by
  unfold l3R
  rw [l3_Q_zero m hm d σ t (L - t) (by omega), l3_Q_zero m hm d σ (t + 1) _ (by omega),
    sub_zero]

theorem l3_R_in (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (t : ℕ) (ht : t + m ≤ L) (σ : ℝ) :
    l3R m L d t σ = max 0 (σ - ∑ j ∈ Finset.range m, d (t + j) -
      ∑ j ∈ Finset.Ico (t + 1) (t + m), l3R m L d j σ) := by
  have hT := l3_telescope (fun j => l3Q m d σ j (L - j)) (t + 1) (m - 1)
  have e1 : t + 1 + (m - 1) = t + m := by omega
  rw [e1] at hT
  unfold l3R
  rw [hT, l3_Q_first m hm d σ (L - t) t (by omega)]
  have e2 : L - t - 1 = L - (t + 1) := by omega
  have e3 : L - t - m = L - (t + m) := by omega
  rw [e2, e3, ← max_sub_sub_right, sub_self]
  unfold l3W
  congr 1
  ring

theorem l3_R_eq (m L : ℕ) (d : ℕ → ℝ) (t : ℕ) :
    reversedFirstExpiry m (L - t) (fun i => d (t + i)) = l3R m L d t := by
  funext σ
  unfold reversedFirstExpiry l3R l3Q
  have e : L - t - 1 = L - (t + 1) := by omega
  have e2 : (fun i => d (t + (i + 1))) = (fun i => d (t + 1 + i)) := by
    funext i; congr 1; omega
  rw [e, e2]

/-- Marks in values `{0, 1}` that are pairwise separated inside a finite set sum to `0` (all
zero) or to `1`. -/
theorem l3_marks_sum (W : Finset ℕ) (M : ℕ → ℝ) (hM : ∀ j ∈ W, M j = 0 ∨ M j = 1)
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
theorem l3_deriv_eq (f : ℝ → ℝ) (s c : ℝ)
    (h : ∀ᶠ σ in 𝓝[≥] s, f σ = f s + c * (σ - s)) :
    derivWithin f (Set.Ici s) s = c := by
  have h1 : HasDerivWithinAt (fun σ => f s + c * (σ - s)) c (Set.Ici s) s := by
    have := (((hasDerivAt_id' s).sub_const s).const_mul c).const_add (f s)
    simpa using this.hasDerivWithinAt
  have h2 : HasDerivWithinAt f c (Set.Ici s) s :=
    h1.congr_of_eventuallyEq h (by simp)
  exact h2.derivWithin (uniqueDiffWithinAt_Ici s)

/-- Step 2 (marks), by backward induction on the date. -/
theorem l3_marks (m L : ℕ) (hm : 1 ≤ m) (Rf : ℕ → ℝ → ℝ) (Zs : ℕ → ℝ) (s : ℝ)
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
    have hsum := l3_marks_sum W M (fun j hj => (IH j hj).1)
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
        rw [hMd]; exact l3_deriv_eq (Rf t) s _ hev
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
        rw [hMd]; exact l3_deriv_eq (Rf t) s 0 hev
      refine ⟨Or.inl hMt, by rw [hMt]; exact hev, fun h1 => ?_⟩
      rw [hMt] at h1; norm_num at h1

/-! ## Pathwise facts for a reversed store of any length -/

theorem l3_mark_facts (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → ℝ) (s : ℝ) :
    (reversedFirstMark m n d s (s + 1) = 0 ∨ reversedFirstMark m n d s (s + 1) = 1) ∧
    (∀ᶠ σ in 𝓝[≥] s, reversedFirstExpiry m n d σ =
      reversedFirstExpiry m n d s + reversedFirstMark m n d s (s + 1) * (σ - s)) := by
  have hE : reversedFirstExpiry m n d = l3R m n d 0 := by
    have h := l3_R_eq m n d 0
    simp only [Nat.sub_zero, zero_add] at h
    exact h
  have hmk := l3_marks m n hm (l3R m n d) (fun t => ∑ j ∈ Finset.range m, d (t + j)) s
    (fun t => derivWithin (l3R m n d t) (Set.Ici s) s) (fun t => rfl)
    (fun t ht σ => l3_R_out m n hm d t ht σ) (fun t ht σ => l3_R_in m n hm d t ht σ)
    (n - 0) 0 rfl
  have hM : reversedFirstMark m n d s (s + 1) = derivWithin (l3R m n d 0) (Set.Ici s) s := by
    unfold reversedFirstMark
    rw [if_pos (lt_add_one s), hE]
  rw [hM, hE]
  exact ⟨hmk.1, hmk.2.1⟩

theorem l3_R_all_nonneg (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (t : ℕ) (σ : ℝ) :
    0 ≤ l3R m L d t σ := by
  rcases Nat.lt_or_ge L (t + m) with ht | ht
  · rw [l3_R_out m L hm d t ht σ]
  · rw [l3_R_in m L hm d t ht σ]; exact le_max_left _ _

theorem l3_R_nonneg (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → ℝ) (σ : ℝ) :
    0 ≤ reversedFirstExpiry m n d σ := by
  have h := l3_R_eq m n d 0
  simp only [Nat.sub_zero, zero_add] at h
  rw [show reversedFirstExpiry m n d = l3R m n d 0 from h]
  exact l3_R_all_nonneg m n hm d 0 σ

theorem l3_R_le (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k) (σ : ℝ)
    (hσ : 0 ≤ σ) : reversedFirstExpiry m n d σ ≤ σ := by
  have h := l3_R_eq m n d 0
  simp only [Nat.sub_zero, zero_add] at h
  rw [show reversedFirstExpiry m n d = l3R m n d 0 from h]
  rcases Nat.lt_or_ge n (0 + m) with ht | ht
  · rw [l3_R_out m n hm d 0 ht σ]; exact hσ
  · rw [l3_R_in m n hm d 0 ht σ]
    have h1 : 0 ≤ ∑ j ∈ Finset.range m, d (0 + j) := Finset.sum_nonneg (fun j _ => hd _)
    have h2 : 0 ≤ ∑ j ∈ Finset.Ico (0 + 1) (0 + m), l3R m n d j σ :=
      Finset.sum_nonneg (fun j _ => l3_R_all_nonneg m n hm d j σ)
    exact max_le hσ (by linarith)

/-- The reversed-store expiries telescope to the packing value. -/
theorem l3_sum_R (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (d : ℕ → ℝ) (σ : ℝ) :
    ∑ t ∈ Finset.range L, reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ =
      packing m L d (fun _ => σ) := by
  have h1 : ∀ t, reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ = l3R m L d t σ := by
    intro t; rw [l3_R_eq]
  rw [Finset.sum_congr rfl (fun t _ => h1 t)]
  have hT : ∑ j ∈ Finset.Ico 0 L, (l3Q m d σ j (L - j) - l3Q m d σ (j + 1) (L - (j + 1))) =
      l3Q m d σ 0 (L - 0) - l3Q m d σ L (L - L) := by
    have := l3_telescope (fun j => l3Q m d σ j (L - j)) 0 L
    rw [zero_add] at this
    exact this
  rw [Finset.range_eq_Ico]
  unfold l3R
  rw [hT, l3_Q_zero m hm d σ L (L - L) (by omega), sub_zero]
  unfold l3Q
  simp only [Nat.sub_zero, zero_add]

/-- Along `s + 1/(j+1)`, the scaled increments of a function that is affine with slope `c` just
to the right of `s` are eventually `c`. -/
theorem l3_seq_lim (f : ℝ → ℝ) (s c : ℝ) (h : ∀ᶠ σ in 𝓝[≥] s, f σ = f s + c * (σ - s)) :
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
theorem l3_slope_lim (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (d : ℕ → ℝ) (s : ℝ) :
    Tendsto (fun σ => (packing m L d (fun _ => σ) - packing m L d (fun _ => s)) / (σ - s))
      (𝓝[>] s)
      (𝓝 (∑ t ∈ Finset.range L, reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1))) := by
  have hall : ∀ᶠ σ in 𝓝[≥] s, ∀ t ∈ Finset.range L,
      reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ =
        reversedFirstExpiry m (L - t) (fun i => d (t + i)) s +
          reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1) * (σ - s) :=
    (Filter.eventually_all_finset _).2
      (fun t _ => (l3_mark_facts m hm (L - t) (fun i => d (t + i)) s).2)
  have hall' := hall.filter_mono (nhdsWithin_mono s Set.Ioi_subset_Ici_self)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hall', self_mem_nhdsWithin] with σ hσ hσs
  have hne : σ - s ≠ 0 := sub_ne_zero.2 (Set.mem_Ioi.1 hσs).ne'
  rw [← l3_sum_R m hm L d σ, ← l3_sum_R m hm L d s, Finset.sum_congr rfl hσ,
    Finset.sum_add_distrib, ← Finset.sum_mul, add_sub_cancel_left, mul_div_assoc,
    div_self hne, mul_one]

/-! ## Measurability -/

/-! ## New pathwise facts: splitting at a clearing demand, left marks, convexity -/

/-- `P_n` at the constant target is convex in the target. -/
theorem l3_packing_convex (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (n : ℕ) :
    ConvexOn ℝ Set.univ (fun u : ℝ => packing m n d (fun _ => u)) := by
  have hc := ((packing_recursion m hm d).2.2 n).1
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have := hc.2 (Set.mem_univ (fun _ : ℕ => x)) (Set.mem_univ (fun _ : ℕ => y)) ha hb hab
  have e : (a • (fun _ : ℕ => x) + b • (fun _ : ℕ => y)) = fun _ => a • x + b • y := by
    funext i; simp
  rw [e] at this
  exact this

/-- Dropping leading periods lowers the packing value. -/
theorem l3_Q_start_mono (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) (b : ℕ) :
    ∀ j a, l3Q m d σ (a + j) (b - (a + j)) ≤ l3Q m d σ a (b - a) := by
  intro j
  induction j with
  | zero => intro a; simp
  | succ j ih =>
    intro a
    have h1 : l3Q m d σ (a + (j + 1)) (b - (a + (j + 1))) ≤
        l3Q m d σ (a + 1) (b - (a + 1)) := by
      have := ih (a + 1)
      rwa [show a + 1 + j = a + (j + 1) by omega] at this
    refine h1.trans ?_
    rcases Nat.lt_or_ge (b - a) m with hb | hb
    · rw [l3_Q_zero m hm d σ a _ hb, l3_Q_zero m hm d σ (a + 1) _ (by omega)]
    · rw [l3_Q_first m hm d σ (b - a) a hb, show b - a - 1 = b - (a + 1) by omega]
      exact le_max_left _ _

/-- A demand `d τ ≥ σ` splits the packing value: no window with positive surplus contains `τ`. -/
theorem l3_split (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (σ : ℝ) (τ b : ℕ)
    (hτ : σ ≤ d τ) (hτb : τ < b) :
    ∀ r a, a + r = τ + 1 → l3Q m d σ a (b - a) =
      l3Q m d σ a (τ - a) + l3Q m d σ (τ + 1) (b - (τ + 1)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro a har
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have ha : a = τ + 1 := by omega
    subst ha
    rw [show τ - (τ + 1) = 0 by omega, l3_Q_zero m hm d σ _ 0 (by omega), zero_add]
  · rcases Nat.lt_or_ge (b - a) m with hb | hb
    · rw [l3_Q_zero m hm d σ a _ hb, l3_Q_zero m hm d σ a (τ - a) (by omega),
        l3_Q_zero m hm d σ (τ + 1) _ (by omega), add_zero]
    · have IH1 := ih (r - 1) (by omega) (a + 1) (by omega)
      rw [l3_Q_first m hm d σ (b - a) a hb, show b - a - 1 = b - (a + 1) by omega, IH1]
      rcases Nat.lt_or_ge τ (a + m) with ham | ham
      · have hW : l3W m d σ a ≤ 0 := by
          unfold l3W
          have hmem : τ - a ∈ Finset.range m := Finset.mem_range.2 (by omega)
          have h1 : d (a + (τ - a)) ≤ ∑ j ∈ Finset.range m, d (a + j) :=
            Finset.single_le_sum (fun j _ => hd (a + j)) hmem
          rw [show a + (τ - a) = τ by omega] at h1
          linarith
        have hQ : l3Q m d σ (a + m) (b - a - m) ≤ l3Q m d σ (τ + 1) (b - (τ + 1)) := by
          have := l3_Q_start_mono m hm d σ b (a + m - (τ + 1)) (τ + 1)
          rw [show τ + 1 + (a + m - (τ + 1)) = a + m by omega] at this
          rwa [show b - a - m = b - (a + m) by omega]
        rw [l3_Q_zero m hm d σ (a + 1) (τ - (a + 1)) (by omega),
          l3_Q_zero m hm d σ a (τ - a) (by omega)]
        simp only [zero_add]
        exact max_eq_left (by linarith)
      · have IH2 := ih (r - m) (by omega) (a + m) (by omega)
        rw [show b - a - m = b - (a + m) by omega, IH2, l3_Q_first m hm d σ (τ - a) a (by omega),
          show τ - a - 1 = τ - (a + 1) by omega, show τ - a - m = τ - (a + m) by omega,
          ← max_add_add_right]
        congr 1
        ring

/-- Below a clearing demand, the block reversed store from `t` and the cycle reversed store
from `t` have the same expiry on the first date. -/
theorem l3_cycle_R (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (σ : ℝ) (t N n : ℕ)
    (hN : 1 ≤ N) (hNn : t + N ≤ n) (hτ : σ ≤ d (t + N - 1)) :
    reversedFirstExpiry m (n - t) (fun i => d (t + i)) σ =
      reversedFirstExpiry m N (fun i => d (t + i)) σ := by
  have e1 := congrFun (l3_R_eq m n d t) σ
  have e2 := congrFun (l3_R_eq m (t + N) d t) σ
  rw [show t + N - t = N by omega] at e2
  rw [e1, e2]
  unfold l3R
  have s1 := l3_split m hm d hd σ (t + N - 1) n hτ (by omega) (t + N - t) t (by omega)
  have s2 := l3_split m hm d hd σ (t + N - 1) n hτ (by omega) (t + N - (t + 1)) (t + 1)
    (by omega)
  have s3 := l3_split m hm d hd σ (t + N - 1) (t + N) hτ (by omega) (t + N - t) t (by omega)
  have s4 := l3_split m hm d hd σ (t + N - 1) (t + N) hτ (by omega) (t + N - (t + 1)) (t + 1)
    (by omega)
  rw [s1, s2, s3, s4]
  ring

/-- The same for the marks, at a level `y ≤ z` when the clearing demand is at least `z`. -/
theorem l3_cycle_M (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (z y : ℝ)
    (hyz : y ≤ z) (t N n : ℕ) (hN : 1 ≤ N) (hNn : t + N ≤ n) (hτ : z ≤ d (t + N - 1)) :
    reversedFirstMark m (n - t) (fun i => d (t + i)) y z =
      reversedFirstMark m N (fun i => d (t + i)) y z := by
  have heq : ∀ σ, σ ≤ z → reversedFirstExpiry m (n - t) (fun i => d (t + i)) σ =
      reversedFirstExpiry m N (fun i => d (t + i)) σ :=
    fun σ hσ => l3_cycle_R m hm d hd σ t N n hN hNn (hσ.trans hτ)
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
theorem l3_deriv_eq_left (f : ℝ → ℝ) (s c : ℝ)
    (h : ∀ᶠ σ in 𝓝[≤] s, f σ = f s + c * (σ - s)) :
    derivWithin f (Set.Iic s) s = c := by
  have h1 : HasDerivWithinAt (fun σ => f s + c * (σ - s)) c (Set.Iic s) s := by
    have := (((hasDerivAt_id' s).sub_const s).const_mul c).const_add (f s)
    simpa using this.hasDerivWithinAt
  have h2 : HasDerivWithinAt f c (Set.Iic s) s :=
    h1.congr_of_eventuallyEq h (by simp)
  exact h2.derivWithin (uniqueDiffWithinAt_Iic s)

/-- Left marks, by backward induction on the date. -/
theorem l3_marks_left (m L : ℕ) (hm : 1 ≤ m) (Rf : ℕ → ℝ → ℝ) (Zs : ℕ → ℝ) (s : ℝ)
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
    have hsum := l3_marks_sum W M (fun j hj => (IH j hj).1)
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
        rw [hMd]; exact l3_deriv_eq_left (Rf t) s _ hev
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
        rw [hMd]; exact l3_deriv_eq_left (Rf t) s 0 hev
      refine ⟨Or.inl hMt, by rw [hMt]; exact hev, fun h1 => ?_⟩
      rw [hMt] at h1; norm_num at h1

theorem l3_mark_facts_left (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → ℝ) (s : ℝ) :
    (derivWithin (reversedFirstExpiry m n d) (Set.Iic s) s = 0 ∨
      derivWithin (reversedFirstExpiry m n d) (Set.Iic s) s = 1) ∧
    (∀ᶠ σ in 𝓝[≤] s, reversedFirstExpiry m n d σ = reversedFirstExpiry m n d s +
      derivWithin (reversedFirstExpiry m n d) (Set.Iic s) s * (σ - s)) := by
  have hE : reversedFirstExpiry m n d = l3R m n d 0 := by
    have h := l3_R_eq m n d 0
    simp only [Nat.sub_zero, zero_add] at h
    exact h
  have hmk := l3_marks_left m n hm (l3R m n d) (fun t => ∑ j ∈ Finset.range m, d (t + j)) s
    (fun t => derivWithin (l3R m n d t) (Set.Iic s) s) (fun t => rfl)
    (fun t ht σ => l3_R_out m n hm d t ht σ) (fun t ht σ => l3_R_in m n hm d t ht σ)
    (n - 0) 0 rfl
  rw [hE]
  exact ⟨hmk.1, hmk.2.1⟩

/-- Every mark is `0` or `1`. -/
theorem l3_mark01 (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → ℝ) (y z : ℝ) :
    reversedFirstMark m n d y z = 0 ∨ reversedFirstMark m n d y z = 1 := by
  by_cases h : y < z
  · have := (l3_mark_facts m hm n d y).1
    unfold reversedFirstMark at this ⊢
    rw [if_pos (lt_add_one y)] at this
    rw [if_pos h]
    exact this
  · unfold reversedFirstMark
    rw [if_neg h]
    exact (l3_mark_facts_left m hm n d y).1

/-- Convexity and a right slope `c` at `y` give `f y - f s ≤ c (y - s)` for every `s`. -/
theorem l3_cvx_right (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) (y c : ℝ)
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
theorem l3_cvx_left (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) (y c : ℝ)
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
theorem l3_P_right (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (d : ℕ → ℝ) (y z : ℝ) (hyz : y < z) :
    ∀ᶠ σ in 𝓝[≥] y, packing m L d (fun _ => σ) = packing m L d (fun _ => y) +
      (∑ t ∈ Finset.range L, reversedFirstMark m (L - t) (fun i => d (t + i)) y z) * (σ - y) := by
  have hall : ∀ᶠ σ in 𝓝[≥] y, ∀ t ∈ Finset.range L,
      reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ =
        reversedFirstExpiry m (L - t) (fun i => d (t + i)) y +
          reversedFirstMark m (L - t) (fun i => d (t + i)) y z * (σ - y) := by
    refine (Filter.eventually_all_finset _).2 (fun t _ => ?_)
    have h := (l3_mark_facts m hm (L - t) (fun i => d (t + i)) y).2
    have e : reversedFirstMark m (L - t) (fun i => d (t + i)) y (y + 1) =
        reversedFirstMark m (L - t) (fun i => d (t + i)) y z := by
      unfold reversedFirstMark; rw [if_pos (lt_add_one y), if_pos hyz]
    rwa [e] at h
  filter_upwards [hall] with σ hσ
  rw [← l3_sum_R m hm L d σ, ← l3_sum_R m hm L d y, Finset.sum_congr rfl hσ,
    Finset.sum_add_distrib, ← Finset.sum_mul]

/-- `P_n` is affine just to the left of `y ≥ z` with slope the sum of the block marks. -/
theorem l3_P_left (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (d : ℕ → ℝ) (y z : ℝ) (hyz : ¬ y < z) :
    ∀ᶠ σ in 𝓝[≤] y, packing m L d (fun _ => σ) = packing m L d (fun _ => y) +
      (∑ t ∈ Finset.range L, reversedFirstMark m (L - t) (fun i => d (t + i)) y z) * (σ - y) := by
  have hall : ∀ᶠ σ in 𝓝[≤] y, ∀ t ∈ Finset.range L,
      reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ =
        reversedFirstExpiry m (L - t) (fun i => d (t + i)) y +
          reversedFirstMark m (L - t) (fun i => d (t + i)) y z * (σ - y) := by
    refine (Filter.eventually_all_finset _).2 (fun t _ => ?_)
    have h := (l3_mark_facts_left m hm (L - t) (fun i => d (t + i)) y).2
    unfold reversedFirstMark; rw [if_neg hyz]
    exact h
  filter_upwards [hall] with σ hσ
  rw [← l3_sum_R m hm L d σ, ← l3_sum_R m hm L d y, Finset.sum_congr rfl hσ,
    Finset.sum_add_distrib, ← Finset.sum_mul]

/-- Pathwise subgradient bound for `P_n` at `y ≤ z`. -/
theorem l3_P_sub (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (d : ℕ → ℝ) (y z s : ℝ) (hyz : y ≤ z)
    (hs : s ≤ z) :
    packing m L d (fun _ => y) - packing m L d (fun _ => s) ≤
      (∑ t ∈ Finset.range L, reversedFirstMark m (L - t) (fun i => d (t + i)) y z) * (y - s) := by
  have hcv := l3_packing_convex m hm d L
  by_cases hlt : y < z
  · exact l3_cvx_right (fun u => packing m L d (fun _ => u)) hcv y _
      (l3_P_right m hm L d y z hlt) s
  · have hyz' : y = z := le_antisymm hyz (not_lt.1 hlt)
    exact l3_cvx_left (fun u => packing m L d (fun _ => u)) hcv y _
      (l3_P_left m hm L d y z hlt) s (hyz' ▸ hs)

theorem l3_packing_succ_ge (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (n : ℕ) :
    packing m n d y ≤ packing m (n + 1) d y := by
  have pr := packing_recursion m hm d
  rcases Nat.lt_or_ge (n + 1) m with h1 | h1
  · rw [pr.1 y n (by omega), pr.1 y (n + 1) h1]
  · rw [pr.2.1 y (n + 1) h1, show n + 1 - 1 = n by omega]; exact le_max_left _ _

theorem l3_packing_mono_n (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (k n : ℕ) (hkn : k ≤ n) :
    packing m k d y ≤ packing m n d y := by
  induction n with
  | zero => rw [Nat.le_zero.1 hkn]
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact (ih (by omega)).trans (l3_packing_succ_ge m hm d y n)
    · rw [show k = n + 1 by omega]

/-- Raising the target from `s` to `s'` raises `P_n` by at most `s' - s` per demand below `s'`. -/
theorem l3_count_bound (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (s s' : ℝ)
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
      have hmono := l3_packing_mono_n m hm d (fun _ => s') (n - m) (n - 1) (by omega)
      rw [max_eq_left (by linarith)]
      have := le_max_left (packing m (n - 1) d (fun _ => s))
        (packing m (n - m) d (fun _ => s) + (s - ∑ j ∈ Finset.range m, d (n - m + j)))
      linarith

/-! ## Demand environments (copied from adjusted_target_lower_bound) -/

lemma l3_D_meas {μ : Measure ℝ} (S : DemandEnv μ) (t : ℕ) : Measurable (S.D t) :=
  (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl

/-- The demands of an environment are almost surely nonnegative. -/
lemma l3_demand_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  have h1 : S.P (S.D t ⁻¹' Set.Iio 0) = 0 := by
    have := Measure.map_apply (μ := S.P) (l3_D_meas S t) (measurableSet_Iio (a := (0 : ℝ)))
    rw [S.law t, hμ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1

/-- `μ(D < z*) ≤ p / (p + h)`. -/
lemma l3_Iio_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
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
theorem l3_box {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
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
theorem l3_law_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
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
  rw [hpre, (l3_box P μ F hFmono D hDF hFle hind hlaw A hA L).2,
    ← Fin.prod_univ_eq_prod_range (fun i => μ (A i)) L]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [hA_def, dif_pos i.isLt]

/-- The demands `D_k, ..., D_{k+L-1}` have law `μ^L` in every environment. -/
lemma l3_law_block {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k L : ℕ) :
    S.P.map (fun ω (j : Fin L) => S.D (k + j) ω) = Measure.pi (fun _ : Fin L => μ) :=
  l3_law_pi S.P μ (fun n => S.𝓕 (k + n)) (fun a b hab => S.𝓕.mono (by omega))
    (fun n => S.D (k + n)) (fun n => (S.meas (k + n)).mono (S.𝓕.mono (by omega)) le_rfl)
    (fun n => S.𝓕.le _) (fun n => S.indep (k + n)) (fun n => S.law (k + n)) L

/-- `P(D_k, ..., D_{k+r-1} < z) = μ(D < z)^r`. -/
lemma l3_box_low {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k r : ℕ)
    (z : ℝ) : S.P {ω | ∀ j < r, S.D (k + j) ω < z} = μ (Set.Iio z) ^ r := by
  have := (l3_box S.P μ (fun n => S.𝓕 (k + n)) (fun a b hab => S.𝓕.mono (by omega))
    (fun n => S.D (k + n)) (fun n => (S.meas (k + n)).mono (S.𝓕.mono (by omega)) le_rfl)
    (fun n => S.𝓕.le _) (fun n => S.indep (k + n)) (fun n => S.law (k + n))
    (fun _ => Set.Iio z) (fun _ => measurableSet_Iio) r).2
  simpa [Finset.prod_const, Finset.card_range] using this

/-- `{D_k < z, …, D_{k+M-1} < z} ∈ 𝓕_{k+M}`. -/
theorem l3_A_meas {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (k M : ℕ) :
    MeasurableSet[S.𝓕 (k + M)] {ω | ∀ i < M, S.D (k + i) ω < z} := by
  have hset : {ω | ∀ i < M, S.D (k + i) ω < z} =
      ⋂ i ∈ Finset.range M, S.D (k + i) ⁻¹' Set.Iio z := by
    ext ω; simp
  rw [hset]
  refine Finset.measurableSet_biInter _ (fun i hi => ?_)
  have hi' : i < M := Finset.mem_range.1 hi
  exact S.𝓕.mono (by omega) _ ((S.meas (k + i)) measurableSet_Iio)

/-- If `A ⊥ B` and `C ⊥ (A ⊔ B)`, then `(C ⊔ A) ⊥ B`. -/
theorem l3_indep_sup {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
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
noncomputable def l3Sig {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) : MeasurableSpace S.Ω :=
  ⨆ i ∈ Finset.range n, MeasurableSpace.comap (S.D (k + i)) inferInstance

lemma l3Sig_meas {μ : Measure ℝ} (S : DemandEnv μ) (k n i : ℕ) (hi : i < n) :
    Measurable[l3Sig S k n] (S.D (k + i)) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Finset.range n) =>
    MeasurableSpace.comap (S.D (k + j)) inferInstance) i (Finset.mem_range.2 hi))

lemma l3Sig_le_F {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) : l3Sig S k n ≤ S.𝓕 (k + n) := by
  refine iSup₂_le (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  exact (S.meas _).comap_le.trans (S.𝓕.mono (by omega))

lemma l3Sig_le {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) : l3Sig S k n ≤ S.mΩ :=
  (l3Sig_le_F S k n).trans (S.𝓕.le _)

/-- Future demands are independent of the past: `σ(D_k, ..., D_{k+n-1}) ⊥ 𝓕_k`. -/
lemma l3Sig_indep {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) :
    Indep (l3Sig S k n) (S.𝓕 k) S.P := by
  induction n with
  | zero =>
    have e : l3Sig S k 0 = ⊥ := by simp [l3Sig]
    rw [e]; exact indep_bot_left _
  | succ n ih =>
    have e : l3Sig S k (n + 1) =
        MeasurableSpace.comap (S.D (k + n)) inferInstance ⊔ l3Sig S k n := by
      simp only [l3Sig, Finset.range_add_one, Finset.iSup_insert]
    rw [e]
    have hB : S.𝓕 k ≤ S.𝓕 (k + n) := S.𝓕.mono (by omega)
    refine l3_indep_sup _ _ _ (l3Sig_le S k n) (S.𝓕.le _) (l3_D_meas S _).comap_le ih ?_
    exact indep_of_indep_of_le_right (S.indep _) (sup_le (l3Sig_le_F S k n) hB)


/-! ## Clearing lengths (copied from marks_procedure_draws) -/

/-- A clearing cycle has length `0` exactly when no draw from `k` on reaches `z`. -/
theorem l3_CL_eq_zero_iff (ξ : ℕ → ℝ) (z : ℝ) (k : ℕ) :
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
theorem l3_CL_eq_succ_iff (ξ : ℕ → ℝ) (z : ℝ) (k M : ℕ) :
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
theorem l3_lt_CL (ξ : ℕ → ℝ) (z : ℝ) (k M : ℕ) (hM : M < clearingLength ξ z k) :
    ∀ i < M, ξ (k + i) < z := by
  have hne : clearingLength ξ z k ≠ 0 := by omega
  obtain ⟨L, hL⟩ : ∃ L, clearingLength ξ z k = L + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_ne_zero hne).symm⟩
  have := ((l3_CL_eq_succ_iff ξ z k L).1 hL).2
  intro i hi
  exact this i (by omega)


/-! ## The slope estimate on the space of draw sequences -/

/-- `P_n` only depends on the first `n` demands. -/
theorem l3_packing_congr (m n : ℕ) (d d' y : ℕ → ℝ) (hd : ∀ k < n, d k = d' k) :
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

theorem l3_packing_meas2 {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (hm : 1 ≤ m)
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

theorem l3_RFE_meas (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    Measurable (fun q : (ℕ → ℝ) × ℝ => reversedFirstExpiry m n q.1 q.2) := by
  have h1 : Measurable (fun q : (ℕ → ℝ) × ℝ => packing m n (fun k => q.1 k) (fun _ => q.2)) :=
    l3_packing_meas2 m hm (fun k (q : (ℕ → ℝ) × ℝ) => q.1 k) (fun q => q.2) measurable_snd n
      (fun k _ => (measurable_pi_apply k).comp measurable_fst)
  have h2 : Measurable (fun q : (ℕ → ℝ) × ℝ =>
      packing m (n - 1) (fun k => q.1 (k + 1)) (fun _ => q.2)) :=
    l3_packing_meas2 m hm (fun k (q : (ℕ → ℝ) × ℝ) => q.1 (k + 1)) (fun q => q.2)
      measurable_snd (n - 1) (fun k _ => (measurable_pi_apply (k + 1)).comp measurable_fst)
  exact h1.sub h2

/-- The length of the clearing cycle at the start of a sequence is measurable. -/
theorem l3_N_meas (z : ℝ) : Measurable (fun x : ℕ → ℝ => clearingLength x z 0) := by
  refine measurable_to_countable' (fun N => ?_)
  cases N with
  | zero =>
    have hset : (fun x : ℕ → ℝ => clearingLength x z 0) ⁻¹' {0} =
        ⋂ i, {x : ℕ → ℝ | x i < z} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [l3_CL_eq_zero_iff]
      simp
    rw [hset]
    exact MeasurableSet.iInter (fun i => measurableSet_lt (measurable_pi_apply i) measurable_const)
  | succ M =>
    have hset : (fun x : ℕ → ℝ => clearingLength x z 0) ⁻¹' {M + 1} =
        {x : ℕ → ℝ | z ≤ x M} ∩ ⋂ i ∈ Finset.range M, {x : ℕ → ℝ | x i < z} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, Finset.mem_range]
      rw [l3_CL_eq_succ_iff]
      simp
    rw [hset]
    exact (measurableSet_le measurable_const (measurable_pi_apply M)).inter
      (Finset.measurableSet_biInter _
        (fun i _ => measurableSet_lt (measurable_pi_apply i) measurable_const))

theorem l3_seq_lim_left (f : ℝ → ℝ) (s c : ℝ) (h : ∀ᶠ σ in 𝓝[≤] s, f σ = f s + c * (σ - s)) :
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
theorem l3_mark_meas (m : ℕ) (hm : 1 ≤ m) (z : ℝ) (nf : (ℕ → ℝ) → ℕ) (hnf : Measurable nf) :
    Measurable (fun q : (ℕ → ℝ) × ℝ => reversedFirstMark m (nf q.1) q.1 q.2 z) := by
  have h1 : Measurable (fun r : ℕ × ((ℕ → ℝ) × ℝ) => reversedFirstExpiry m r.1 r.2.1 r.2.2) :=
    measurable_from_prod_countable_right (fun n => l3_RFE_meas m hm n)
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
      have := (l3_mark_facts m hm (nf q.1) q.1 q.2).2
      have e : reversedFirstMark m (nf q.1) q.1 q.2 (q.2 + 1) =
          derivWithin (reversedFirstExpiry m (nf q.1) q.1) (Set.Ici q.2) q.2 := by
        unfold reversedFirstMark; rw [if_pos (lt_add_one _)]
      rw [e] at this
      exact l3_seq_lim _ q.2 _ this
  have hL : Measurable (fun q : (ℕ → ℝ) × ℝ =>
      derivWithin (reversedFirstExpiry m (nf q.1) q.1) (Set.Iic q.2) q.2) := by
    refine measurable_of_tendsto_metrizable (f := fun (j : ℕ) (q : (ℕ → ℝ) × ℝ) =>
      ((j : ℝ) + 1) * (reversedFirstExpiry m (nf q.1) q.1 q.2 -
        reversedFirstExpiry m (nf q.1) q.1 (q.2 - 1 / ((j : ℝ) + 1)))) (fun j => ?_) ?_
    · exact measurable_const.mul ((hF _ _ measurable_fst measurable_snd).sub
        (hF _ _ measurable_fst (measurable_snd.sub_const _)))
    · rw [tendsto_pi_nhds]
      intro q
      exact l3_seq_lim_left _ q.2 _ (l3_mark_facts_left m hm (nf q.1) q.1 q.2).2
  have e : (fun q : (ℕ → ℝ) × ℝ => reversedFirstMark m (nf q.1) q.1 q.2 z) = fun q =>
      if q.2 < z then derivWithin (reversedFirstExpiry m (nf q.1) q.1) (Set.Ici q.2) q.2
      else derivWithin (reversedFirstExpiry m (nf q.1) q.1) (Set.Iic q.2) q.2 := by
    funext q; rfl
  rw [e]
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_const) hR hL

/-- The slope estimate of an iteration that starts at the beginning of the sequence `x`. -/
theorem l3_CL_shift (ξ : ℕ → ℝ) (z : ℝ) (k : ℕ) :
    clearingLength (fun i => ξ (k + i)) z 0 = clearingLength ξ z k := by
  unfold clearingLength
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [show k + (0 + N - 1) = k + N - 1 by omega] at h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [show k + (0 + N - 1) = k + N - 1 by omega]⟩

/-! ## The future draws: law, independence, freezing -/

section env
variable {μ : Measure ℝ} (S : DemandEnv μ)

/-- The draws from `k` on form an i.i.d. sequence with law `μ`. -/
theorem l3_law_shift [IsProbabilityMeasure μ] (k : ℕ) :
    S.P.map (fun ω i => S.D (k + i) ω) = Measure.infinitePi (fun _ : ℕ => μ) := by
  apply Measure.eq_infinitePi
  intro s t ht
  have hX : Measurable (fun ω i => S.D (k + i) ω) :=
    measurable_pi_lambda _ (fun i => l3_D_meas S (k + i))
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
  rw [hpre, (l3_box S.P μ (fun n => S.𝓕 (k + n)) (fun a b hab => S.𝓕.mono (by omega))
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
theorem l3_indep_future (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω i => S.D (k + i) ω) MeasurableSpace.pi) (S.𝓕 k) S.P := by
  have hmono : Monotone (fun n => l3Sig S k n) := by
    intro a b hab
    refine iSup₂_le (fun i hi => ?_)
    exact (l3Sig_meas S k b i (by rw [Finset.mem_range] at hi; omega)).comap_le
  have hsup : Indep (⨆ n, l3Sig S k n) (S.𝓕 k) S.P :=
    indep_iSup_of_directed_le (fun n => l3Sig_indep S k n) (fun n => l3Sig_le S k n)
      (S.𝓕.le k) hmono.directed_le
  refine indep_of_indep_of_le_left hsup ?_
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le (fun i => ?_)
  exact ((l3Sig_meas S k (i + 1) i (by omega)).comap_le).trans
    (le_iSup (fun n => l3Sig S k n) (i + 1))

end env

/-- Freezing an independent sequence: `E F(V, X) = E ∫ F(V, x) dν(x)` when `X ⊥ V` has law `ν`. -/
theorem l3_freeze {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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



/-! ## Packing bounds (copied from reversed_store_expectations) -/


/-- Pathwise, `|P_n(s) - P_n(t)| ≤ n |s - t|` (from `one_level_guarantee_root`). -/
theorem l3_packing_lip (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s t : ℝ) (n : ℕ) :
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
theorem l3_packing_nonneg (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (n : ℕ) :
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
theorem l3_packing_zero_nonpos (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t)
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

lemma l3_int_mis (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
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
lemma l3_g_right (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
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
    integral_mono (((l3_int_mis μ hint h p s).add hI).sub (integrable_const ((y - s) * p)))
      (l3_int_mis μ hint h p y) hpt
  rw [integral_sub, integral_add (l3_int_mis μ hint h p s) hI,
    integral_indicator_const _ measurableSet_Iic, integral_const, probReal_univ, smul_eq_mul,
    smul_eq_mul, one_mul, measureReal_def] at hmono
  · linarith
  · exact (l3_int_mis μ hint h p s).add hI
  · exact integrable_const _

/-- Left subgradient of `g` at `s`. -/
lemma l3_g_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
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
    integral_mono (((l3_int_mis μ hint h p s).add hI).sub (integrable_const ((y - s) * p)))
      (l3_int_mis μ hint h p y) hpt
  rw [integral_sub, integral_add (l3_int_mis μ hint h p s) hI,
    integral_indicator_const _ measurableSet_Iio, integral_const, probReal_univ, smul_eq_mul,
    smul_eq_mul, one_mul, measureReal_def] at hmono
  · linarith
  · exact (l3_int_mis μ hint h p s).add hI
  · exact integrable_const _

/-- The newsvendor target meets the critical fractile: `p / (p + h) ≤ F(z*)`. -/
theorem l3_cdf_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (h p : ℝ) (hh : 0 < h)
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
lemma l3_mis_min (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) (y : ℝ) :
    mismatch μ h p (min y (nvTarget μ h p)) ≤ mismatch μ h p y := by
  rcases le_total y (nvTarget μ h p) with hy | hy
  · rw [min_eq_left hy]
  · rw [min_eq_right hy]
    have h1 := l3_g_right μ hint h p hh.le hp.le (nvTarget μ h p) y hy
    have h2 := mul_le_mul_of_nonneg_left (l3_cdf_ge μ h p hh hp) (by linarith : (0 : ℝ) ≤ p + h)
    have e : (p + h) * (p / (p + h)) = p := by field_simp
    have h3 := mul_nonneg (sub_nonneg.2 hy)
      (by linarith : (0 : ℝ) ≤ (p + h) * (μ (Set.Iic (nvTarget μ h p))).toReal - p)
    linarith

lemma l3_max0_lip (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]; exact abs_max_sub_max_le_abs a b 0

/-- `g` is Lipschitz with constant `h + p`. -/
lemma l3_mis_lip (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s t : ℝ) :
    |mismatch μ h p s - mismatch μ h p t| ≤ (h + p) * |s - t| := by
  unfold mismatch
  rw [← integral_sub (l3_int_mis μ hint h p s) (l3_int_mis μ hint h p t)]
  have hb : ∀ x : ℝ, |h * max 0 (s - x) + p * max 0 (x - s)
      - (h * max 0 (t - x) + p * max 0 (x - t))| ≤ (h + p) * |s - t| := by
    intro x
    have k1 := l3_max0_lip (s - x) (t - x)
    have k2 := l3_max0_lip (x - s) (x - t)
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

lemma l3_mis_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) : Continuous (fun s => mismatch μ h p s) :=
  (LipschitzWith.of_dist_le' (K := h + p) (fun s t => by
    simpa only [Real.dist_eq] using l3_mis_lip μ hint h p hh hp s t)).continuous


/-! ## The long-run expiry rate `W`: bounds on its increments -/

section rate
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ)

theorem l3_int_packing (hμ : μ (Set.Iio 0) = 0) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (σ : ℝ) :
    Integrable (fun ω => packing m n (fun k => S.D k ω) (fun _ => σ)) S.P := by
  have hmeas : Measurable (fun ω => packing m n (fun k => S.D k ω) (fun _ => σ)) :=
    l3_packing_meas2 m hm (fun k ω => S.D k ω) (fun _ => σ) measurable_const n
      (fun k _ => l3_D_meas S k)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (n * |σ|) ?_
  filter_upwards [l3_demand_nonneg hμ S] with ω hω
  have h0 : packing m n (fun k => S.D k ω) (fun _ => 0) = 0 :=
    le_antisymm (l3_packing_zero_nonpos m hm _ (fun k => hω _) n) (l3_packing_nonneg m hm _ _ n)
  have h1 := l3_packing_lip m hm (fun k => S.D k ω) σ 0 n
  rw [h0, sub_zero, sub_zero] at h1
  rw [Real.norm_eq_abs]; exact h1

/-- Passing a bound on block differences to the limit. -/
theorem l3_lim_le (A B : ℕ → ℝ) (a b c K : ℝ) (hA : Tendsto (fun n : ℕ => A n / n) atTop (𝓝 a))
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
theorem l3_W_count (hμ : μ (Set.Iio 0) = 0) (m : ℕ) (hm : 1 ≤ m) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ)))
    (s s' : ℝ) (hs : 0 ≤ s) (hss : s ≤ s') :
    W s' - W s ≤ (s' - s) * (μ (Set.Iio s')).toReal := by
  refine l3_lim_le _ _ _ _ _ 0 (hW s' (hs.trans hss)) (hW s hs) (fun n _ => ?_)
  rw [add_zero, ← integral_sub (l3_int_packing S hμ m hm n s') (l3_int_packing S hμ m hm n s)]
  have hind : ∀ t, Integrable (fun ω => if S.D t ω < s' then (1 : ℝ) else 0) S.P := fun t =>
    Integrable.of_bound ((Measurable.ite (measurableSet_lt (l3_D_meas S t) measurable_const)
      measurable_const measurable_const).aestronglyMeasurable) 1
      (ae_of_all _ (fun ω => by split_ifs <;> norm_num))
  have hint : Integrable (fun ω => (s' - s) *
      ∑ t ∈ Finset.range n, (if S.D t ω < s' then (1 : ℝ) else 0)) S.P :=
    (integrable_finsetSum _ (fun t _ => hind t)).const_mul _
  have hle : ∫ ω, (packing m n (fun k => S.D k ω) (fun _ => s') -
      packing m n (fun k => S.D k ω) (fun _ => s)) ∂S.P ≤
      ∫ ω, (s' - s) * ∑ t ∈ Finset.range n, (if S.D t ω < s' then (1 : ℝ) else 0) ∂S.P := by
    refine integral_mono_ae ((l3_int_packing S hμ m hm n s').sub
      (l3_int_packing S hμ m hm n s)) hint ?_
    filter_upwards [l3_demand_nonneg hμ S] with ω hω
    exact l3_count_bound m hm (fun k => S.D k ω) hω s s' hs hss n
  refine hle.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ (fun t _ => hind t)]
  have e : ∀ t ∈ Finset.range n, ∫ ω, (if S.D t ω < s' then (1 : ℝ) else 0) ∂S.P =
      (μ (Set.Iio s')).toReal := by
    intro t _
    have e1 : (fun ω => if S.D t ω < s' then (1 : ℝ) else 0) =
        Set.indicator {ω | S.D t ω < s'} 1 := by
      funext ω; simp [Set.indicator_apply]
    rw [e1, integral_indicator_one (measurableSet_lt (l3_D_meas S t) measurable_const),
      measureReal_def]
    have e2 : S.P {ω | S.D t ω < s'} = μ (Set.Iio s') := by
      have := Measure.map_apply (μ := S.P) (l3_D_meas S t) (measurableSet_Iio (a := s'))
      rw [S.law t] at this
      exact this.symm
    rw [e2]
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- `W(y) - W(s) ≤ m̄(y) (y - s)` for `y, s ∈ [0, z]`, with `m̄(y)` the mean mark of a fresh
clearing cycle. -/
theorem l3_W_sub (hμ : μ (Set.Iio 0) = 0) (m : ℕ) (hm : 1 ≤ m) (W : ℝ → ℝ)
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
  refine l3_lim_le _ _ _ _ _ (|y - s| * (1 / (1 - q))) (hW y hy0) (hW s hs0) (fun n _ => ?_)
  rw [← integral_sub (l3_int_packing S hμ m hm n y) (l3_int_packing S hμ m hm n s)]
  have hfm : Measurable (fun q : (ℕ → ℝ) × ℝ => reversedFirstMark m (clearingLength q.1 z 0) q.1 q.2 z) :=
    l3_mark_meas m hm z (fun x => clearingLength x z 0) (l3_N_meas z)
  have hgm : Measurable (fun q : (ℕ → ℝ) × ℝ => reversedFirstMark m (n - 0) q.1 q.2 z) :=
    l3_mark_meas m hm z (fun _ => n - 0) measurable_const
  have hX : ∀ t, Measurable (fun ω i => S.D (t + i) ω) := fun t =>
    measurable_pi_lambda _ (fun i => l3_D_meas S (t + i))
  have hM0m : ∀ t, Measurable (fun ω => reversedFirstMark m (clearingLength
      (fun i => S.D (t + i) ω) z 0) (fun i => S.D (t + i) ω) y z) := fun t =>
    hfm.comp ((hX t).prodMk measurable_const)
  have hM0i : ∀ t, Integrable (fun ω => reversedFirstMark m (clearingLength
      (fun i => S.D (t + i) ω) z 0) (fun i => S.D (t + i) ω) y z) S.P := fun t =>
    Integrable.of_bound (hM0m t).aestronglyMeasurable 1 (ae_of_all _ (fun ω => by
      rcases l3_mark01 m hm (clearingLength (fun i => S.D (t + i) ω) z 0)
        (fun i => S.D (t + i) ω) y z with h | h <;> rw [h] <;> norm_num))
  set E : ℕ → Set S.Ω := fun t => {ω | ∀ i < n - t, S.D (t + i) ω < z} with hE
  have hEm : ∀ t, MeasurableSet (E t) := fun t => by
    have : E t = ⋂ i ∈ Finset.range (n - t), S.D (t + i) ⁻¹' Set.Iio z := by
      ext ω; simp [hE]
    rw [this]
    exact Finset.measurableSet_biInter _ (fun i _ => (l3_D_meas S _) measurableSet_Iio)
  have hEi : ∀ t, Integrable ((E t).indicator (fun _ => (1 : ℝ))) S.P := fun t =>
    (integrable_const 1).indicator (hEm t)
  -- the pathwise bound
  have hpath : ∀ᵐ ω ∂S.P, packing m n (fun k => S.D k ω) (fun _ => y) -
      packing m n (fun k => S.D k ω) (fun _ => s) ≤
      (y - s) * ∑ t ∈ Finset.range n, reversedFirstMark m (clearingLength
        (fun i => S.D (t + i) ω) z 0) (fun i => S.D (t + i) ω) y z +
      |y - s| * ∑ t ∈ Finset.range n, (E t).indicator (fun _ => (1 : ℝ)) ω := by
    filter_upwards [l3_demand_nonneg hμ S] with ω hω
    have h1 := l3_P_sub m hm n (fun k => S.D k ω) y z s hyz hsz
    have h2 : ∀ t ∈ Finset.range n,
        |reversedFirstMark m (n - t) (fun i => S.D (t + i) ω) y z -
          reversedFirstMark m (clearingLength (fun i => S.D (t + i) ω) z 0)
            (fun i => S.D (t + i) ω) y z| ≤ (E t).indicator (fun _ => (1 : ℝ)) ω := by
      intro t ht
      by_cases hEt : ω ∈ E t
      · rw [Set.indicator_of_mem hEt]
        rcases l3_mark01 m hm (n - t) (fun i => S.D (t + i) ω) y z with ha | ha <;>
        rcases l3_mark01 m hm (clearingLength (fun i => S.D (t + i) ω) z 0)
          (fun i => S.D (t + i) ω) y z with hb | hb <;> rw [ha, hb] <;> norm_num
      · rw [Set.indicator_of_notMem hEt]
        simp only [hE, Set.mem_ofPred_eq, not_forall, not_lt] at hEt
        obtain ⟨i, hi, hzi⟩ := hEt
        have hCL : clearingLength (fun k => S.D k ω) z t ≠ 0 := by
          intro h0
          have := (l3_CL_eq_zero_iff (fun k => S.D k ω) z t).1 h0 i
          linarith
        obtain ⟨M, hM⟩ : ∃ M, clearingLength (fun k => S.D k ω) z t = M + 1 :=
          ⟨_, (Nat.succ_pred_eq_of_ne_zero hCL).symm⟩
        have hMs := (l3_CL_eq_succ_iff (fun k => S.D k ω) z t M).1 hM
        have hMi : M ≤ i := by
          by_contra hcon
          have := hMs.2 i (by omega)
          linarith
        have hsh : clearingLength (fun i => S.D (t + i) ω) z 0 =
            clearingLength (fun k => S.D k ω) z t := l3_CL_shift (fun k => S.D k ω) z t
        rw [hsh, hM, l3_cycle_M m hm (fun k => S.D k ω) hω z y hyz t (M + 1) n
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
  refine (integral_mono_ae ((l3_int_packing S hμ m hm n y).sub
    (l3_int_packing S hμ m hm n s)) hint hpath).trans ?_
  rw [integral_add ((integrable_finsetSum _ (fun t _ => hM0i t)).const_mul _)
    ((integrable_finsetSum _ (fun t _ => hEi t)).const_mul _), integral_const_mul,
    integral_const_mul, integral_finsetSum _ (fun t _ => hM0i t),
    integral_finsetSum _ (fun t _ => hEi t)]
  have eM : ∀ t ∈ Finset.range n, ∫ ω, reversedFirstMark m (clearingLength
      (fun i => S.D (t + i) ω) z 0) (fun i => S.D (t + i) ω) y z ∂S.P = mbar := by
    intro t _
    have hf1 : Measurable (fun x : ℕ → ℝ => reversedFirstMark m (clearingLength x z 0) x y z) :=
      hfm.comp (measurable_id.prodMk measurable_const)
    rw [hmbar, hν, ← l3_law_shift S t]
    exact (integral_map (hX t).aemeasurable hf1.aestronglyMeasurable).symm
  have eE : ∀ t ∈ Finset.range n, ∫ ω, (E t).indicator (fun _ => (1 : ℝ)) ω ∂S.P =
      q ^ (n - t) := by
    intro t _
    rw [integral_indicator_const _ (hEm t), smul_eq_mul, mul_one, measureReal_def]
    simp only [hE]
    rw [l3_box_low S t (n - t) z, ENNReal.toReal_pow]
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

/-! ## Constant targets on any environment -/


/-- Every bucket of the pre-order stock is nonnegative. -/
lemma l3_preInv_nonneg (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, 0 ≤ preInv m d y t k := by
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

theorem l3_postOrder_neg (m : ℕ) (x : ℕ → ℝ) (hx : 0 ≤ ∑ j ∈ Finset.range m, x j) (c : ℝ)
    (hc : c ≤ 0) : postOrder m x c = postOrder m x 0 := by
  funext k
  unfold postOrder
  split_ifs
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  · rfl

theorem l3_preInv_neg (m : ℕ) (d : ℕ → ℝ) (c : ℝ) (hc : c ≤ 0) :
    ∀ t, preInv m d (fun _ => c) t = preInv m d (fun _ => 0) t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [preInv]
    rw [ih, l3_postOrder_neg m _
      (Finset.sum_nonneg (fun j _ => l3_preInv_nonneg m d (fun _ => 0) t j)) c hc]

/-- A negative constant target never orders, like the target `0`. -/
theorem l3_avg_neg {μ : Measure ℝ} (S' : DemandEnv μ) (m : ℕ) (h p w c : ℝ) (hc : c ≤ 0) :
    avgCost S' m h p w (fun _ _ => c) = avgCost S' m h p w (fun _ _ => 0) := by
  have hpc : ∀ d : ℕ → ℝ, ∀ t, periodCost m h p w d (fun _ => c) t =
      periodCost m h p w d (fun _ => 0) t := by
    intro d t
    have hpo : postInv m d (fun _ => c) t = postInv m d (fun _ => 0) t := by
      unfold postInv
      rw [l3_preInv_neg m d c hc t, l3_postOrder_neg m _
        (Finset.sum_nonneg (fun j _ => l3_preInv_nonneg m d (fun _ => 0) t j)) c hc]
    unfold periodCost stockAfterOrder expiry
    rw [hpo]
  unfold avgCost
  simp only [hpc]

theorem l3_E_env {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (m : ℕ)
    (hm : 1 ≤ m) (n : ℕ) (σ : ℝ) :
    ∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P =
      ∫ x, packing m n (fun k => if hk : k < n then x ⟨k, hk⟩ else 0) (fun _ => σ)
        ∂(Measure.pi (fun _ : Fin n => μ)) := by
  have hV : Measurable (fun ω (i : Fin n) => S.D (0 + i) ω) :=
    measurable_pi_lambda _ (fun i => l3_D_meas S _)
  have hFm : Measurable (fun x : Fin n → ℝ =>
      packing m n (fun k => if hk : k < n then x ⟨k, hk⟩ else 0) (fun _ => σ)) :=
    l3_packing_meas2 m hm (fun k (x : Fin n → ℝ) => if hk : k < n then x ⟨k, hk⟩ else 0)
      (fun _ => σ) measurable_const n (fun k _ => by
        by_cases hk : k < n
        · simp only [hk, dite_true]; exact measurable_pi_apply _
        · simp only [hk, dite_false]; exact measurable_const)
  rw [← l3_law_block S 0 n, integral_map hV.aemeasurable hFm.aestronglyMeasurable]
  congr 1
  funext ω
  apply l3_packing_congr
  intro k hk
  rw [dif_pos hk]
  simp

/-- The long-run cost of a nonnegative constant target is the same on every environment. -/
theorem l3_avg_const {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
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
    rw [l3_E_env S' m hm n c, l3_E_env S m hm n c]
  rw [hW'eq, e]

/-- A lower bound on `C_1`: every one-value menu is a constant target. -/
theorem l3_menu_ge (μ : Measure ℝ) (m : ℕ) (h p w : ℝ) (v : ℝ≥0∞)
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
lemma l3_mis_convex (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) :
    ConvexOn ℝ Set.univ (fun s => mismatch μ h p s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  unfold mismatch
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((l3_int_mis μ hint h p x).const_mul a)
      ((l3_int_mis μ hint h p y).const_mul b)]
  refine integral_mono (l3_int_mis μ hint h p _)
    (((l3_int_mis μ hint h p x).const_mul a).add ((l3_int_mis μ hint h p y).const_mul b))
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


/-! ## Copied from newsvendor_cap -/

lemma l3_postInv_nonneg (m : ℕ) (d y : ℕ → ℝ) (t k : ℕ) : 0 ≤ postInv m d y t k := by
  unfold postInv postOrder
  split_ifs
  · exact add_nonneg (l3_preInv_nonneg m d y t k) (le_max_left _ _)
  · exact l3_preInv_nonneg m d y t k

lemma l3_expiry_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ expiry m d y t := by
  unfold expiry leftover
  exact le_min (l3_postInv_nonneg m d y t 0) (le_max_left _ _)

lemma l3_stock_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ stockAfterOrder m d y t :=
  Finset.sum_nonneg (fun k _ => l3_postInv_nonneg m d y t k)

lemma l3_sum_postOrder (m : ℕ) (hm : 1 ≤ m) (x : ℕ → ℝ) (r : ℝ) :
    ∑ k ∈ Finset.range m, postOrder m x r k = max (∑ k ∈ Finset.range m, x k) r := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 : ∀ k ∈ Finset.range m', postOrder (m' + 1) x r k = x k := by
    intro k hk
    have := Finset.mem_range.1 hk
    unfold postOrder
    rw [if_neg (by omega)]
  have h2 : postOrder (m' + 1) x r m' = x m' + max 0 (r - ∑ j ∈ Finset.range (m' + 1), x j) := by
    unfold postOrder
    rw [if_pos (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_congr rfl h1, h2]
  set T := ∑ j ∈ Finset.range (m' + 1), x j with hT
  have hT' : T = ∑ k ∈ Finset.range m', x k + x m' := Finset.sum_range_succ _ _
  rcases le_total r T with h | h
  · rw [max_eq_left (by linarith : r - T ≤ 0), max_eq_left h]
    linarith
  · rw [max_eq_right (by linarith : 0 ≤ r - T), max_eq_right h]
    linarith

lemma l3_sum_age (m : ℕ) (hm : 1 ≤ m) (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k) (d : ℝ) :
    ∑ k ∈ Finset.range m, ageStock m v d k ≤ ∑ k ∈ Finset.range m, v k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast : ageStock (m' + 1) v d m' = 0 := by
    unfold ageStock; rw [if_neg (by omega)]
  have hle : ∀ k ∈ Finset.range m', ageStock (m' + 1) v d k ≤ v (k + 1) := by
    intro k hk
    have := Finset.mem_range.1 hk
    unfold ageStock
    rw [if_pos (by omega)]
    exact min_le_left _ _
  rw [hlast, add_zero]
  have := Finset.sum_le_sum hle
  linarith [hv 0]

/-- Stock after ordering is `max I_t y_t`. -/
lemma l3_stock_eq (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    stockAfterOrder m d y t = max (∑ k ∈ Finset.range m, preInv m d y t k) (y t) :=
  l3_sum_postOrder m hm _ _

/-- With targets at most `z`, the on-hand inventory stays at most `max 0 z`. -/
lemma l3_onhand_le (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (z : ℝ) (hy : ∀ t, y t ≤ z) (t : ℕ) :
    ∑ k ∈ Finset.range m, preInv m d y t k ≤ max 0 z := by
  induction t with
  | zero => simp [preInv]
  | succ t ih =>
    simp only [preInv]
    refine (l3_sum_age m hm _ (fun k => l3_postInv_nonneg m d y t k) (d t)).trans ?_
    show ∑ k ∈ Finset.range m, postOrder m (preInv m d y t) (y t) k ≤ max 0 z
    rw [l3_sum_postOrder m hm]
    exact max_le ih ((hy t).trans (le_max_right _ _))

/-- Under targets at most `z ≥ 0`, the stock after ordering lies in `[y_t, z]`. -/
lemma l3_stock_bounds (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (hy : ∀ t, y t ≤ z) (t : ℕ) :
    y t ≤ stockAfterOrder m d y t ∧ stockAfterOrder m d y t ≤ z := by
  rw [l3_stock_eq m hm]
  have := l3_onhand_le m hm d y z hy t
  rw [max_eq_right hz] at this
  exact ⟨le_max_right _ _, max_le this (hy t)⟩

/-! ## Requesting the stock after ordering reproduces the dynamics -/

lemma l3_postOrder_max (m : ℕ) (x : ℕ → ℝ) (r : ℝ) :
    postOrder m x (max (∑ j ∈ Finset.range m, x j) r) = postOrder m x r := by
  funext k
  unfold postOrder
  split_ifs
  · congr 1
    rcases le_total (∑ j ∈ Finset.range m, x j) r with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, sub_self, max_eq_left le_rfl, max_eq_left (by linarith)]
  · rfl

lemma l3_preInv_Y (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) :
    ∀ t, preInv m d (fun k => stockAfterOrder m d y k) t = preInv m d y t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [preInv]
    rw [ih, l3_stock_eq m hm d y t, l3_postOrder_max]

lemma l3_postInv_Y (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    postInv m d (fun k => stockAfterOrder m d y k) t = postInv m d y t := by
  simp only [postInv]
  rw [l3_preInv_Y m hm d y t, l3_stock_eq m hm d y t, l3_postOrder_max]

lemma l3_expiry_Y (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    expiry m d (fun k => stockAfterOrder m d y k) t = expiry m d y t := by
  show leftover (postInv m d (fun k => stockAfterOrder m d y k) t) (d t) 0 =
    leftover (postInv m d y t) (d t) 0
  rw [l3_postInv_Y m hm d y t]

/-- Pathwise: capping the stock requests at `z` does not raise the total expiry. -/
lemma l3_expiry_cap (m : ℕ) (hm : 1 ≤ m) (d y y' : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t)
    (hy'0 : ∀ t, 0 ≤ y' t) (hy' : ∀ t, y' t ≤ stockAfterOrder m d y t) (n : ℕ) :
    ∑ t ∈ Finset.range n, expiry m d y' t ≤ ∑ t ∈ Finset.range n, expiry m d y t := by
  have hY0 : ∀ t, 0 ≤ (fun k => stockAfterOrder m d y k) t := fun t => l3_stock_nonneg m d y t
  rw [fifo_expiry_eq_packing m hm d y' hd hy'0 n]
  have e : ∑ t ∈ Finset.range n, expiry m d y t =
      ∑ t ∈ Finset.range n, expiry m d (fun k => stockAfterOrder m d y k) t :=
    Finset.sum_congr rfl (fun t _ => (l3_expiry_Y m hm d y t).symm)
  rw [e, fifo_expiry_eq_packing m hm d _ hd hY0 n]
  exact ((packing_recursion m hm d).2.2 n).2 (fun t => hy' t)

/-! ## Demand environments and measurability -/


lemma l3_postOrder_meas (m k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => postOrder m z.1 z.2 k) := by
  unfold postOrder
  by_cases hk : k = m - 1
  · simp only [if_pos hk]
    exact ((measurable_pi_apply k).comp measurable_fst).add (measurable_const.max
      (measurable_snd.sub (Finset.measurable_sum _
        (fun j _ => (measurable_pi_apply j).comp measurable_fst))))
  · simp only [if_neg hk]
    exact (measurable_pi_apply k).comp measurable_fst

lemma l3_leftover_meas (k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => leftover z.1 z.2 k) := by
  unfold leftover
  exact ((measurable_pi_apply k).comp measurable_fst).min (measurable_const.max
    ((Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp measurable_fst)).sub
      measurable_snd))

lemma l3_age_meas (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => ageStock m (postOrder m z.1 z.2.1) z.2.2) := by
  have hpo : Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => postOrder m z.1 z.2.1) :=
    measurable_pi_lambda _ (fun j => (l3_postOrder_meas m j).comp
      (measurable_fst.prodMk measurable_snd.fst))
  refine measurable_pi_lambda _ (fun k => ?_)
  simp only [ageStock]
  split_ifs
  · exact (l3_leftover_meas (k + 1)).comp (hpo.prodMk measurable_snd.snd)
  · exact measurable_const

lemma l3_preInv_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m : ℕ) (t : ℕ) :
    Measurable[T.𝓕 t] (fun ω => preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) := by
  induction t with
  | zero => simp only [preInv]; exact measurable_const
  | succ t ih =>
    simp only [preInv]
    have h1 : Measurable[T.𝓕 (t + 1)]
        (fun ω => preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) :=
      ih.mono (T.𝓕.mono (Nat.le_succ t)) le_rfl
    have h2 : Measurable[T.𝓕 (t + 1)] (π.y t) :=
      (π.adapted t).mono (T.𝓕.mono (Nat.le_succ t)) le_rfl
    exact (l3_age_meas m).comp (h1.prodMk (h2.prodMk (T.meas t)))

lemma l3_Y_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m i : ℕ) :
    Measurable[T.𝓕 i]
      (fun ω => stockAfterOrder m (fun k => T.D k ω) (fun k => π.y k ω) i) := by
  show Measurable[T.𝓕 i] (fun ω => ∑ k ∈ Finset.range m,
    postOrder m (preInv m (fun k => T.D k ω) (fun k => π.y k ω) i) (π.y i ω) k)
  exact (Finset.measurable_sum _ (fun k _ => l3_postOrder_meas m k)).comp
    ((l3_preInv_meas T π m i).prodMk (π.adapted i))

/-! ## The one-period cost `g` -/


/-- Right subgradient of `g` at `s`: `g(y) ≥ g(s) + (y - s)((p + h) F(s) - p)` for all `y`. -/
lemma l3_g_sub (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s y : ℝ) :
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
    integral_mono (((l3_int_mis μ hint h p s).add hI).sub (integrable_const ((y - s) * p)))
      (l3_int_mis μ hint h p y) hpt
  rw [integral_sub, integral_add (l3_int_mis μ hint h p s) hI,
    integral_indicator_const _ measurableSet_Iic, integral_const, probReal_univ, smul_eq_mul,
    smul_eq_mul, one_mul, measureReal_def] at hmono
  · linarith
  · exact (l3_int_mis μ hint h p s).add hI
  · exact integrable_const _

/-- Left subgradient of `g` at `s`. -/
lemma l3_g_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s y : ℝ) :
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
    integral_mono (((l3_int_mis μ hint h p s).add hI).sub (integrable_const ((y - s) * p)))
      (l3_int_mis μ hint h p y) hpt
  rw [integral_sub, integral_add (l3_int_mis μ hint h p s) hI,
    integral_indicator_const _ measurableSet_Iio, integral_const, probReal_univ, smul_eq_mul,
    smul_eq_mul, one_mul, measureReal_def] at hmono
  · linarith
  · exact (l3_int_mis μ hint h p s).add hI
  · exact integrable_const _


/-- `g` is nonincreasing below the newsvendor target. -/
lemma l3_mis_anti (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (h p : ℝ) (hh : 0 < h) (hp : 0 < p) (y y' : ℝ) (hyy : y ≤ y')
    (hy' : y' ≤ nvTarget μ h p) : mismatch μ h p y' ≤ mismatch μ h p y := by
  have h1 := l3_g_lt μ hint h p hh.le hp.le y' y
  have h2 : (μ (Set.Iio y')).toReal ≤ (μ (Set.Iio (nvTarget μ h p))).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iio_subset_Iio hy'))
  have h3 := l3_Iio_le μ hμ h p hh hp
  have h4 : (p + h) * (μ (Set.Iio y')).toReal - p ≤ 0 := by
    have e : (p + h) * (p / (p + h)) = p := by field_simp
    have := mul_le_mul_of_nonneg_left (h2.trans h3) (by linarith : (0 : ℝ) ≤ p + h)
    linarith
  have h5 := mul_nonneg_of_nonpos_of_nonpos (by linarith : y - y' ≤ 0) h4
  linarith

/-- `g` is at least `g(z*)` above `z*`. -/
lemma l3_mis_above (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) (y : ℝ) (hy : nvTarget μ h p ≤ y) :
    mismatch μ h p (nvTarget μ h p) ≤ mismatch μ h p y := by
  have h1 := l3_g_sub μ hint h p hh.le hp.le (nvTarget μ h p) y
  have hF := l3_cdf_ge μ h p hh hp
  have h4 : 0 ≤ (p + h) * (μ (Set.Iic (nvTarget μ h p))).toReal - p := by
    have e : (p + h) * (p / (p + h)) = p := by field_simp
    have := mul_le_mul_of_nonneg_left hF (by linarith : (0 : ℝ) ≤ p + h)
    linarith
  have h5 := mul_nonneg (by linarith : (0 : ℝ) ≤ y - nvTarget μ h p) h4
  linarith


/-! ## Freezing the demand of a period -/

lemma l3_freezeL {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {V : Ω → β} (hX : Measurable X)
    (hV : Measurable V) (hind : IndepFun X V P) (F : α × β → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (X ω, V ω) ∂P = ∫⁻ ω, ∫⁻ v, F (X ω, v) ∂(P.map V) ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hV.aemeasurable).1 hind
  calc ∫⁻ ω, F (X ω, V ω) ∂P = ∫⁻ z, F z ∂(P.map (fun ω => (X ω, V ω))) :=
        (lintegral_map hF (hX.prodMk hV)).symm
    _ = ∫⁻ z, F z ∂((P.map X).prod (P.map V)) := by rw [hmap]
    _ = ∫⁻ x, ∫⁻ v, F (x, v) ∂(P.map V) ∂(P.map X) := lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ ω, ∫⁻ v, F (X ω, v) ∂(P.map V) ∂P := lintegral_map hF.lintegral_prod_right' hX

/-- `E[h (Y - D_t)⁺ + p (D_t - Y)⁺] = E g(Y)` for `𝓕_t`-measurable `Y`. -/
lemma l3_freezeHS (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ) (h p : ℝ)
    (hh : 0 ≤ h) (hp : 0 ≤ p) (S : DemandEnv μ) (t : ℕ) (Y : S.Ω → ℝ)
    (hY : Measurable[S.𝓕 t] Y) :
    ∫⁻ ω, ENNReal.ofReal (h * max 0 (Y ω - S.D t ω) + p * max 0 (S.D t ω - Y ω)) ∂S.P
      = ∫⁻ ω, ENNReal.ofReal (mismatch μ h p (Y ω)) ∂S.P := by
  have hYm : Measurable Y := hY.mono (S.𝓕.le t) le_rfl
  have hind : IndepFun Y (S.D t) S.P := by
    have h1 : Indep (MeasurableSpace.comap (S.D t) inferInstance)
        (MeasurableSpace.comap Y inferInstance) S.P :=
      indep_of_indep_of_le_right (S.indep t) hY.comap_le
    exact ((IndepFun_iff_Indep _ _ _).2 h1).symm
  have hF : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (h * max 0 (z.1 - z.2) + p * max 0 (z.2 - z.1))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.max
      (measurable_fst.sub measurable_snd))).add (measurable_const.mul (measurable_const.max
      (measurable_snd.sub measurable_fst))))
  have hfr := l3_freezeL hYm (l3_D_meas S t) hind _ hF
  rw [S.law t] at hfr
  have hinner : ∀ y : ℝ, ∫⁻ v, ENNReal.ofReal (h * max 0 (y - v) + p * max 0 (v - y)) ∂μ
      = ENNReal.ofReal (mismatch μ h p y) := by
    intro y
    unfold mismatch
    rw [ofReal_integral_eq_lintegral_ofReal (l3_int_mis μ hint h p y)
      (Eventually.of_forall (fun v => add_nonneg (mul_nonneg hh (le_max_left _ _))
        (mul_nonneg hp (le_max_left _ _))))]
  simp only at hfr
  rw [hfr]
  simp_rw [hinner]

/-! ## Summing over periods -/

lemma l3_sum_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ≥0∞) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∫⁻ ω, f i ω ∂P ≤ ∫⁻ ω, ∑ i ∈ Finset.range n, f i ω ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (add_le_add ih le_rfl).trans (le_lintegral_add _ _)

/-- Splitting `∑ ofReal (a_t + w e_t)` into its two parts. -/
lemma l3_splitR (n : ℕ) (a e : ℕ → ℝ) (w : ℝ) (hw : 0 ≤ w) (ha : ∀ t, 0 ≤ a t)
    (he : ∀ t, 0 ≤ e t) :
    ∑ t ∈ Finset.range n, ENNReal.ofReal (a t + w * e t)
      = ∑ t ∈ Finset.range n, ENNReal.ofReal (a t) +
        ENNReal.ofReal (w * ∑ t ∈ Finset.range n, e t) := by
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg hw (he t)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun t _ => ENNReal.ofReal_add (ha t) (mul_nonneg hw (he t)))

/-! ## The capped policy -/




/-! ## Part A: the right derivative of `W` and the first condition -/

/-- The unrestricted optimum is at most the cost of any policy on any environment. -/
theorem l3_opt_le {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w : ℝ) (π : Policy S) :
    optCost μ m h p w ≤ avgCost S m h p w π.y :=
  iInf_le_of_le S (iInf_le _ π)

/-- The constant target as a policy. -/
noncomputable def l3_constPol {μ : Measure ℝ} (S : DemandEnv μ) (c : ℝ) : Policy S where
  y := fun _ _ => c
  adapted := fun _ => measurable_const

theorem l3_opt_le_const {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w c : ℝ) :
    optCost μ m h p w ≤ avgCost S m h p w (fun _ _ => c) :=
  l3_opt_le S m h p w (l3_constPol S c)

/-- `W ≥ 0` on `[0, ∞)`. -/
theorem l3_W_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (m : ℕ)
    (hm : 1 ≤ m) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ)))
    (σ : ℝ) (hσ : 0 ≤ σ) : 0 ≤ W σ := by
  refine ge_of_tendsto (hW σ hσ) (Eventually.of_forall (fun n => ?_))
  exact div_nonneg (integral_nonneg (fun ω => l3_packing_nonneg m hm _ _ n)) (Nat.cast_nonneg n)

theorem l3_mis_nonneg (μ : Measure ℝ) (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (y : ℝ) :
    0 ≤ mismatch μ h p y :=
  integral_nonneg (fun x => add_nonneg (mul_nonneg hh (le_max_left _ _))
    (mul_nonneg hp (le_max_left _ _)))

/-- A convex nondecreasing function on `[0, ∞)` has a right derivative at every `s ≥ 0`. -/
theorem l3_rderiv_exists (W : ℝ → ℝ) (hmono : MonotoneOn W (Set.Ici 0))
    (hconv : ConvexOn ℝ (Set.Ici 0) W) (s : ℝ) (hs : 0 ≤ s) :
    ∃ d, HasDerivWithinAt W d (Set.Ici s) s := by
  have hmon : MonotoneOn (slope W s) (Set.Ioi s) := by
    intro x hx y hy hxy
    have hx' : s < x := hx
    have hy' : s < y := hy
    simp only [slope_def_field]
    exact hconv.secant_mono (Set.mem_Ici.2 hs) (Set.mem_Ici.2 (hs.trans hx'.le))
      (Set.mem_Ici.2 (hs.trans hy'.le)) (ne_of_gt hx') (ne_of_gt hy') hxy
  have hbdd : BddBelow (slope W s '' Set.Ioi s) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx' : s < x := hx
    rw [slope_def_field]
    have : W s ≤ W x := hmono (Set.mem_Ici.2 hs) (Set.mem_Ici.2 (hs.trans hx'.le)) hx'.le
    exact div_nonneg (by linarith) (by linarith)
  refine ⟨sInf (slope W s '' Set.Ioi s), ?_⟩
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope]
  have e : Set.Ioi s \ {s} = Set.Ioi s := Set.sdiff_singleton_eq_self (lt_irrefl s)
  rw [e]
  exact hmon.tendsto_nhdsGT hbdd

/-- The slope of `W` to the right of `s` tends to the right derivative. -/
theorem l3_slope_tendsto (W : ℝ → ℝ) (s d : ℝ) (hd : HasDerivWithinAt W d (Set.Ici s) s) :
    Tendsto (slope W s) (𝓝[>] s) (𝓝 d) := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope] at hd
  have e : Set.Ioi s \ {s} = Set.Ioi s := Set.sdiff_singleton_eq_self (lt_irrefl s)
  rwa [e] at hd

/-- The cdf is right continuous. -/
theorem l3_cdf_right (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    Tendsto (fun σ => (μ (Set.Iic σ)).toReal) (𝓝[>] s) (𝓝 ((μ (Set.Iic s)).toReal)) := by
  have hcdf : ∀ y, (μ (Set.Iic y)).toReal = cdf μ y := fun y => by
    rw [cdf_eq_real, measureReal_def]
  simp only [hcdf]
  exact ((cdf μ).right_continuous s).tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)

/-- Optimality of a fixed target `s ≥ 0` gives `C(s) ≤ C(σ)` for every `σ ≥ 0`. -/
theorem l3_C_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ)))
    (s : ℝ) (hs : 0 ≤ s) (hopt : avgCost S m h p w (fun _ _ => s) = optCost μ m h p w)
    (σ : ℝ) (hσ : 0 ≤ σ) :
    mismatch μ h p s + w * W s ≤ mismatch μ h p σ + w * W σ := by
  have h1 := l3_opt_le_const S m h p w σ
  rw [← hopt, l3_avg_const hμ hint m hm h p w hh hp hw S S W hW s hs,
    l3_avg_const hμ hint m hm h p w hh hp hw S S W hW σ hσ] at h1
  have h2 : 0 ≤ mismatch μ h p σ + w * W σ :=
    add_nonneg (l3_mis_nonneg μ h p hh.le hp.le σ) (mul_nonneg hw (l3_W_nonneg S m hm W hW σ hσ))
  exact (ENNReal.ofReal_le_ofReal_iff h2).1 h1

/-- The first condition of Lemma 3. -/
theorem l3_cond1 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ)))
    (s : ℝ) (hs : 0 ≤ s) (hopt : avgCost S m h p w (fun _ _ => s) = optCost μ m h p w)
    (d : ℝ) (hd : HasDerivWithinAt W d (Set.Ici s) s) :
    p - (p + h) * (μ (Set.Iic s)).toReal ≤ w * d := by
  have hev : ∀ᶠ σ in 𝓝[>] s, p - (p + h) * (μ (Set.Iic σ)).toReal ≤ w * slope W s σ := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ' : s < σ := hσ
    have hC := l3_C_le hμ hint m hm h p w hh hp hw S W hW s hs hopt σ (hs.trans hσ'.le)
    have hg := l3_g_lt μ hint h p hh.le hp.le σ s
    have hF : (μ (Set.Iio σ)).toReal ≤ (μ (Set.Iic σ)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.Iio_subset_Iic_self)
    have hpos : 0 < σ - s := by linarith
    have key : 0 ≤ (σ - s) * ((p + h) * (μ (Set.Iic σ)).toReal - p) + w * (W σ - W s) := by
      have := mul_le_mul_of_nonneg_left hF (by linarith : (0 : ℝ) ≤ p + h)
      nlinarith
    rw [slope_def_field, mul_div_assoc', le_div_iff₀ hpos]
    nlinarith
  have hL : Tendsto (fun σ => p - (p + h) * (μ (Set.Iic σ)).toReal) (𝓝[>] s)
      (𝓝 (p - (p + h) * (μ (Set.Iic s)).toReal)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (l3_cdf_right μ s))
  have hR : Tendsto (fun σ => w * slope W s σ) (𝓝[>] s) (𝓝 (w * d)) :=
    tendsto_const_nhds.mul (l3_slope_tendsto W s d hd)
  exact le_of_tendsto_of_tendsto hL hR hev



/-! ## Part B: the expiry frequency `b(s)` is the probability of positive first-date expiry
of a clearing cycle. -/

/-- First-date reversed expiry over the clearing cycle at the start of `x`. -/
noncomputable def l3Rc (m : ℕ) (z s : ℝ) (x : ℕ → ℝ) : ℝ :=
  reversedFirstExpiry m (clearingLength x z 0) x s

/-! ### Packing reversal (copied from packing_reversal) -/

lemma l3_ws_rev (m n : ℕ) (d : ℕ → ℝ) (s : ℝ) (i : ℕ) (hi : i + m ≤ n) :
    windowSurplus m (fun k => d (n - 1 - k)) (fun _ => s) i =
      windowSurplus m d (fun _ => s) (n - m - i) := by
  unfold windowSurplus
  congr 1
  rw [← Finset.sum_range_reflect (fun j => d (n - m - i + j)) m]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  show d (n - 1 - (i + j)) = d (n - m - i + (m - 1 - j))
  congr 1
  omega

lemma l3_wc_image (m n : ℕ) (J : Finset ℕ) (hJ : J ∈ windowCollections m n) :
    J.image (fun i => n - m - i) ∈ windowCollections m n := by
  obtain ⟨h1, h2⟩ := hJ
  refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · rw [Finset.mem_image] at hi
    obtain ⟨a, ha, rfl⟩ := hi
    have := h1 a ha
    omega
  · rw [Finset.mem_image] at hi hj
    obtain ⟨a, ha, rfl⟩ := hi
    obtain ⟨b, hb, rfl⟩ := hj
    have ha' := h1 a ha
    have hb' := h1 b hb
    have hba : b < a := by omega
    have := h2 b hb a ha hba
    omega

lemma l3_inj (m n : ℕ) (J : Finset ℕ) (hJ : J ∈ windowCollections m n) :
    Set.InjOn (fun i => n - m - i) (J : Set ℕ) := by
  intro a ha b hb hab
  have ha' := hJ.1 a ha
  have hb' := hJ.1 b hb
  simp only at hab
  omega

lemma l3_sum_image (m n : ℕ) (d : ℕ → ℝ) (s : ℝ) (J : Finset ℕ)
    (hJ : J ∈ windowCollections m n) :
    ∑ i ∈ J.image (fun i => n - m - i), windowSurplus m (fun k => d (n - 1 - k)) (fun _ => s) i =
      ∑ i ∈ J, windowSurplus m d (fun _ => s) i := by
  rw [Finset.sum_image (l3_inj m n J hJ)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := hJ.1 i hi
  rw [l3_ws_rev m n d s (n - m - i) (by omega)]
  congr 1
  omega

lemma l3_sum_image' (m n : ℕ) (d : ℕ → ℝ) (s : ℝ) (J : Finset ℕ)
    (hJ : J ∈ windowCollections m n) :
    ∑ i ∈ J.image (fun i => n - m - i), windowSurplus m d (fun _ => s) i =
      ∑ i ∈ J, windowSurplus m (fun k => d (n - 1 - k)) (fun _ => s) i := by
  rw [Finset.sum_image (l3_inj m n J hJ)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := hJ.1 i hi
  rw [l3_ws_rev m n d s i hi']

lemma l3_packing_rev (m n : ℕ) (d : ℕ → ℝ) (s : ℝ) :
    packing m n d (fun _ => s) = packing m n (fun k => d (n - 1 - k)) (fun _ => s) := by
  unfold packing
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J.image (fun i => n - m - i), l3_wc_image m n J hJ,
      (l3_sum_image m n d s J hJ).symm⟩
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J.image (fun i => n - m - i), l3_wc_image m n J hJ,
      (l3_sum_image' m n d s J hJ).symm⟩

/-! ### Forward expiry as a reversed first-date expiry -/

theorem l3_rfe_congr (m n : ℕ) (d d' : ℕ → ℝ) (hd : ∀ k < n, d k = d' k) (σ : ℝ) :
    reversedFirstExpiry m n d σ = reversedFirstExpiry m n d' σ := by
  unfold reversedFirstExpiry
  rw [l3_packing_congr m n d d' _ hd,
    l3_packing_congr m (n - 1) (fun i => d (i + 1)) (fun i => d' (i + 1)) _
      (fun k hk => hd _ (by omega))]

/-- The expiry on date `t` of the store that starts empty is the first-date expiry of the
reversed store on the demands `d t, d (t - 1), …, d 0`. -/
theorem l3_expiry_rev (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k) (s : ℝ)
    (hs : 0 ≤ s) (t : ℕ) :
    expiry m d (fun _ => s) t = reversedFirstExpiry m (t + 1) (fun k => d (t - k)) s := by
  have h1 := fifo_expiry_eq_packing m hm d (fun _ => s) hd (fun _ => hs) (t + 1)
  have h0 := fifo_expiry_eq_packing m hm d (fun _ => s) hd (fun _ => hs) t
  rw [Finset.sum_range_succ] at h1
  have e1 : expiry m d (fun _ => s) t =
      packing m (t + 1) d (fun _ => s) - packing m t d (fun _ => s) := by linarith
  rw [e1]
  unfold reversedFirstExpiry
  have a1 : packing m (t + 1) d (fun _ => s) = packing m (t + 1) (fun k => d (t - k)) (fun _ => s) := by
    rw [l3_packing_rev m (t + 1) d s]
    apply l3_packing_congr
    intro k hk; congr 1 <;> omega
  have a2 : packing m t d (fun _ => s) =
      packing m (t + 1 - 1) (fun i => d (t - (i + 1))) (fun _ => s) := by
    rw [l3_packing_rev m t d s, show t + 1 - 1 = t by omega]
    apply l3_packing_congr
    intro k hk; congr 1 <;> omega
  rw [a1, a2]

/-! ### The law of a reversed block -/

theorem l3_law_rev {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (L : ℕ) :
    S.P.map (fun ω (i : Fin L) => S.D (L - 1 - i) ω) = Measure.pi (fun _ : Fin L => μ) := by
  have hV : Measurable (fun ω (i : Fin L) => S.D (L - 1 - i) ω) :=
    measurable_pi_lambda _ (fun i => l3_D_meas S _)
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  rw [Measure.map_apply hV (MeasurableSet.univ_pi hs)]
  set A : ℕ → Set ℝ := fun j => if hj : j < L then s ⟨L - 1 - j, by omega⟩ else Set.univ
    with hA_def
  have hA : ∀ j, MeasurableSet (A j) := fun j => by
    simp only [hA_def]
    split_ifs with hj
    · exact hs _
    · exact MeasurableSet.univ
  have hpre : (fun ω (i : Fin L) => S.D (L - 1 - i) ω) ⁻¹' Set.univ.pi s =
      {ω | ∀ j < L, S.D j ω ∈ A j} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, hA_def]
    constructor
    · intro hω j hj
      rw [dif_pos hj]
      have := hω ⟨L - 1 - j, by omega⟩
      simp only at this
      rwa [show L - 1 - (L - 1 - j) = j by omega] at this
    · intro hω i
      have := hω (L - 1 - i) (by omega)
      rw [dif_pos (by omega)] at this
      have e : (⟨L - 1 - (L - 1 - (i : ℕ)), by omega⟩ : Fin L) = i := Fin.ext (by simp; omega)
      rwa [e] at this
  rw [hpre, (l3_box S.P μ (fun n => S.𝓕 n) (fun a b hab => S.𝓕.mono hab) S.D S.meas
    (fun n => S.𝓕.le n) S.indep S.law A hA L).2,
    ← Fin.prod_univ_eq_prod_range (fun j => μ (A j)) L]
  refine Fintype.prod_equiv Fin.revPerm _ _ (fun i => ?_)
  simp only [hA_def, dif_pos i.isLt, Fin.revPerm_apply]
  congr 2
  ext
  simp [Fin.val_rev]
  omega

/-- Extension of a finite block by zeros. -/
noncomputable def l3ext (n : ℕ) (v : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then v ⟨k, hk⟩ else 0

theorem l3ext_meas (n k : ℕ) : Measurable (fun v : Fin n → ℝ => l3ext n v k) := by
  unfold l3ext
  by_cases hk : k < n
  · simp only [hk, dite_true]; exact measurable_pi_apply _
  · simp only [hk, dite_false]; exact measurable_const

theorem l3ext_meas' (n : ℕ) : Measurable (fun v : Fin n → ℝ => l3ext n v) :=
  measurable_pi_lambda _ (fun k => l3ext_meas n k)

/-- First-date reversed expiry of a finite block. -/
noncomputable def l3Phi (m n : ℕ) (s : ℝ) (v : Fin n → ℝ) : ℝ :=
  reversedFirstExpiry m n (l3ext n v) s

theorem l3Phi_meas (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (s : ℝ) : Measurable (l3Phi m n s) := by
  have h := (l3_RFE_meas m hm n).comp ((l3ext_meas' n).prodMk (measurable_const (a := s)))
  exact h

/-- Positive expiry on date `t` has the probability of positive first-date reversed expiry on
the first `t + 1` demands. -/
theorem l3_Pexp {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (hs : 0 ≤ s) (t : ℕ) :
    S.P {ω | 0 < expiry m (fun k => S.D k ω) (fun _ => s) t} =
      S.P {ω | 0 < reversedFirstExpiry m (t + 1) (fun k => S.D k ω) s} := by
  have h1 : S.P {ω | 0 < expiry m (fun k => S.D k ω) (fun _ => s) t} =
      S.P {ω | 0 < reversedFirstExpiry m (t + 1) (fun k => S.D (t - k) ω) s} := by
    refine measure_congr ?_
    filter_upwards [l3_demand_nonneg hμ S] with ω hω
    simp only [eq_iff_iff]
    show 0 < expiry m (fun k => S.D k ω) (fun _ => s) t ↔
      0 < reversedFirstExpiry m (t + 1) (fun k => S.D (t - k) ω) s
    rw [l3_expiry_rev m hm _ hω s hs t]
  rw [h1]
  have hset : MeasurableSet {v : Fin (t + 1) → ℝ | 0 < l3Phi m (t + 1) s v} :=
    measurableSet_lt measurable_const (l3Phi_meas m hm (t + 1) s)
  have hVr : Measurable (fun ω (i : Fin (t + 1)) => S.D (t + 1 - 1 - i) ω) :=
    measurable_pi_lambda _ (fun i => l3_D_meas S _)
  have hV : Measurable (fun ω (i : Fin (t + 1)) => S.D (0 + i) ω) :=
    measurable_pi_lambda _ (fun i => l3_D_meas S _)
  have e1 : {ω | 0 < reversedFirstExpiry m (t + 1) (fun k => S.D (t - k) ω) s} =
      (fun ω (i : Fin (t + 1)) => S.D (t + 1 - 1 - i) ω) ⁻¹' {v | 0 < l3Phi m (t + 1) s v} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, l3Phi]
    rw [l3_rfe_congr m (t + 1) (fun k => S.D (t - k) ω)
      (l3ext (t + 1) (fun i : Fin (t + 1) => S.D (t + 1 - 1 - i) ω))
      (fun k hk => by simp only [l3ext, dif_pos hk]; congr 1)]
  have e2 : {ω | 0 < reversedFirstExpiry m (t + 1) (fun k => S.D k ω) s} =
      (fun ω (i : Fin (t + 1)) => S.D (0 + i) ω) ⁻¹' {v | 0 < l3Phi m (t + 1) s v} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, l3Phi]
    rw [l3_rfe_congr m (t + 1) (fun k => S.D k ω)
      (l3ext (t + 1) (fun i : Fin (t + 1) => S.D (0 + i) ω))
      (fun k hk => by simp only [l3ext, dif_pos hk, zero_add])]
  rw [e1, e2, ← Measure.map_apply hVr hset, ← Measure.map_apply hV hset, l3_law_rev S (t + 1),
    l3_law_block S 0 (t + 1)]

/-! ### Block versus cycle, and the Cesàro limit -/

theorem l3Rc_meas2 (m : ℕ) (hm : 1 ≤ m) (z : ℝ) :
    Measurable (fun q : (ℕ → ℝ) × ℝ => l3Rc m z q.2 q.1) := by
  have h1 : Measurable (fun r : ℕ × ((ℕ → ℝ) × ℝ) => reversedFirstExpiry m r.1 r.2.1 r.2.2) :=
    measurable_from_prod_countable_right (fun n => l3_RFE_meas m hm n)
  have h2 : Measurable (fun q : (ℕ → ℝ) × ℝ => (clearingLength q.1 z 0, q)) :=
    ((l3_N_meas z).comp measurable_fst).prodMk measurable_id
  have h3 := h1.comp h2
  unfold l3Rc
  exact h3

theorem l3Rc_meas (m : ℕ) (hm : 1 ≤ m) (z s : ℝ) : Measurable (fun x => l3Rc m z s x) := by
  have h2 : Measurable (fun x : ℕ → ℝ => (x, s)) := measurable_id.prodMk measurable_const
  have h3 := (l3Rc_meas2 m hm z).comp h2
  exact h3

/-- With a clearing demand among the first `n`, the block reversed store and the cycle
reversed store agree on the first date. -/
theorem l3_block_cycle (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k) (z s : ℝ)
    (hsz : s ≤ z) (n : ℕ) (hex : ∃ j < n, z ≤ d j) :
    reversedFirstExpiry m n d s = l3Rc m z s d := by
  obtain ⟨j, hjn, hj⟩ := hex
  have hCL : clearingLength d z 0 ≠ 0 := by
    intro h0
    have := (l3_CL_eq_zero_iff d z 0).1 h0 j
    rw [zero_add] at this
    linarith
  obtain ⟨M, hM⟩ : ∃ M, clearingLength d z 0 = M + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_ne_zero hCL).symm⟩
  have hMs := (l3_CL_eq_succ_iff d z 0 M).1 hM
  have hMj : M ≤ j := by
    by_contra hc
    have := hMs.2 j (by omega)
    rw [zero_add] at this
    linarith
  have hτ : s ≤ d (0 + (M + 1) - 1) := by
    rw [show 0 + (M + 1) - 1 = M by omega]
    have := hMs.1
    rw [zero_add] at this
    linarith
  have key := l3_cycle_R m hm d hd s 0 (M + 1) n (by omega) (by omega) hτ
  simp only [Nat.sub_zero, zero_add] at key
  unfold l3Rc
  rw [hM]
  exact key

theorem l3_Pblock {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) (z s : ℝ) (hsz : s ≤ z) (n : ℕ) :
    S.P {ω | 0 < reversedFirstExpiry m n (fun k => S.D k ω) s} ≤
        S.P {ω | 0 < l3Rc m z s (fun k => S.D k ω)} + μ (Set.Iio z) ^ n ∧
      S.P {ω | 0 < l3Rc m z s (fun k => S.D k ω)} ≤
        S.P {ω | 0 < reversedFirstExpiry m n (fun k => S.D k ω) s} + μ (Set.Iio z) ^ n := by
  have hC := l3_box_low S 0 n z
  set C := {ω | ∀ j < n, S.D (0 + j) ω < z} with hCdef
  constructor
  · calc S.P {ω | 0 < reversedFirstExpiry m n (fun k => S.D k ω) s}
        ≤ S.P ({ω | 0 < l3Rc m z s (fun k => S.D k ω)} ∪ C) := by
          refine measure_mono_ae ?_
          filter_upwards [l3_demand_nonneg hμ S] with ω hω
          intro hA
          show ω ∈ {ω | 0 < l3Rc m z s (fun k => S.D k ω)} ∪ C
          by_cases hc : ∀ j < n, S.D (0 + j) ω < z
          · exact Or.inr hc
          · left
            push Not at hc
            obtain ⟨j, hj, hzj⟩ := hc
            have e := l3_block_cycle m hm (fun k => S.D k ω) hω z s hsz n
              ⟨j, hj, by rw [zero_add] at hzj; exact hzj⟩
            show 0 < l3Rc m z s (fun k => S.D k ω)
            rw [← e]; exact hA
      _ ≤ _ := by rw [← hC]; exact measure_union_le _ _
  · calc S.P {ω | 0 < l3Rc m z s (fun k => S.D k ω)}
        ≤ S.P ({ω | 0 < reversedFirstExpiry m n (fun k => S.D k ω) s} ∪ C) := by
          refine measure_mono_ae ?_
          filter_upwards [l3_demand_nonneg hμ S] with ω hω
          intro hA
          show ω ∈ {ω | 0 < reversedFirstExpiry m n (fun k => S.D k ω) s} ∪ C
          by_cases hc : ∀ j < n, S.D (0 + j) ω < z
          · exact Or.inr hc
          · left
            push Not at hc
            obtain ⟨j, hj, hzj⟩ := hc
            have e := l3_block_cycle m hm (fun k => S.D k ω) hω z s hsz n
              ⟨j, hj, by rw [zero_add] at hzj; exact hzj⟩
            show 0 < reversedFirstExpiry m n (fun k => S.D k ω) s
            rw [e]; exact hA
      _ ≤ _ := by rw [← hC]; exact measure_union_le _ _

/-- Cesàro averages of a sequence within `q^(t+1)` of `β` converge to `β`. -/
theorem l3_cesaro (a : ℕ → ℝ≥0∞) (β q : ℝ≥0∞) (hq : q < 1) (ha : ∀ t, a t ≤ 1) (hβ : β ≤ 1)
    (h1 : ∀ t, a t ≤ β + q ^ (t + 1)) (h2 : ∀ t, β ≤ a t + q ^ (t + 1)) :
    limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range n, a t) atTop = β := by
  have hqt : q ≠ ⊤ := ne_top_of_lt (hq.trans ENNReal.one_lt_top)
  have hat : ∀ t, a t ≠ ⊤ := fun t => ne_top_of_le_ne_top ENNReal.one_ne_top (ha t)
  have hβt : β ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hβ
  set qr := q.toReal with hqr
  have hqr0 : 0 ≤ qr := ENNReal.toReal_nonneg
  have hqr1 : qr < 1 := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hq
    simpa using this
  have b1 : ∀ t, (a t).toReal ≤ β.toReal + qr ^ (t + 1) := by
    intro t
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hβt, ENNReal.pow_ne_top hqt⟩) (h1 t)
    rwa [ENNReal.toReal_add hβt (ENNReal.pow_ne_top hqt), ENNReal.toReal_pow] at this
  have b2 : ∀ t, β.toReal ≤ (a t).toReal + qr ^ (t + 1) := by
    intro t
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hat t, ENNReal.pow_ne_top hqt⟩) (h2 t)
    rwa [ENNReal.toReal_add (hat t) (ENNReal.pow_ne_top hqt), ENNReal.toReal_pow] at this
  set K := 1 / (1 - qr) with hK
  have hgeom : ∀ n, ∑ t ∈ Finset.range n, qr ^ (t + 1) ≤ K := by
    intro n
    have e2 : ∑ t ∈ Finset.range n, qr ^ (t + 1) ≤ ∑ t ∈ Finset.range n, qr ^ t :=
      Finset.sum_le_sum (fun t _ => by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hqr0 t) hqr1.le)
    have e3 := geom_sum_Ico_le_of_lt_one hqr0 hqr1 (m := 0) (n := n)
    rw [pow_zero, ← Finset.range_eq_Ico] at e3
    linarith
  set r : ℕ → ℝ := fun n => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (a t).toReal with hr
  have hKn : Tendsto (fun n : ℕ => K * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
  have hrt : Tendsto r atTop (𝓝 β.toReal) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => β.toReal - K * (n : ℝ)⁻¹) (h := fun n : ℕ => β.toReal + K * (n : ℝ)⁻¹)
      ?_ ?_ ?_ ?_
    · simpa using tendsto_const_nhds.sub hKn
    · simpa using tendsto_const_nhds.add hKn
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hsum := Finset.sum_le_sum (fun t (_ : t ∈ Finset.range n) => b2 t)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib] at hsum
      have hg := hgeom n
      simp only [hr]
      rw [inv_mul_eq_div, le_div_iff₀ hnpos]
      have e : (β.toReal - K * (n : ℝ)⁻¹) * n = n * β.toReal - K := by field_simp
      rw [e]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hsum := Finset.sum_le_sum (fun t (_ : t ∈ Finset.range n) => b1 t)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hg := hgeom n
      simp only [hr]
      rw [inv_mul_eq_div, div_le_iff₀ hnpos]
      have e : (β.toReal + K * (n : ℝ)⁻¹) * n = n * β.toReal + K := by field_simp
      rw [e]
      linarith
  have he : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range n, a t = ENNReal.ofReal (r n) := by
    intro n hn
    have hs : ∑ t ∈ Finset.range n, a t =
        ENNReal.ofReal (∑ t ∈ Finset.range n, (a t).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => ENNReal.toReal_nonneg)]
      exact Finset.sum_congr rfl (fun t _ => (ENNReal.ofReal_toReal (hat t)).symm)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hs]
    simp only [hr]
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hnpos.le), ENNReal.ofReal_inv_of_pos hnpos,
      ENNReal.ofReal_natCast]
  have hT : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range n, a t) atTop (𝓝 β) := by
    have := ENNReal.tendsto_ofReal hrt
    rw [ENNReal.ofReal_toReal hβt] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (he n hn).symm
  exact hT.limsup_eq

/-- `b(s)` is the probability that the first date of a clearing cycle has positive reversed
expiry. -/
theorem l3_freq_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) (z s : ℝ) (hq : μ (Set.Iio z) < 1) (hs : 0 ≤ s)
    (hsz : s ≤ z) :
    expiryFrequency S m s = Measure.infinitePi (fun _ : ℕ => μ) {x | 0 < l3Rc m z s x} := by
  have hX : Measurable (fun ω i => S.D (0 + i) ω) :=
    measurable_pi_lambda _ (fun i => l3_D_meas S (0 + i))
  have hset : MeasurableSet {x : ℕ → ℝ | 0 < l3Rc m z s x} :=
    measurableSet_lt measurable_const (l3Rc_meas m hm z s)
  have hlaw : S.P {ω | 0 < l3Rc m z s (fun k => S.D k ω)} =
      Measure.infinitePi (fun _ : ℕ => μ) {x | 0 < l3Rc m z s x} := by
    rw [← l3_law_shift S 0, Measure.map_apply hX hset]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, zero_add]
  unfold expiryFrequency
  rw [← hlaw]
  refine l3_cesaro _ _ (μ (Set.Iio z)) hq (fun t => prob_le_one) prob_le_one (fun t => ?_)
    (fun t => ?_)
  · rw [l3_Pexp hμ S m hm s hs t]; exact (l3_Pblock hμ S m hm z s hsz (t + 1)).1
  · rw [l3_Pexp hμ S m hm s hs t]; exact (l3_Pblock hμ S m hm z s hsz (t + 1)).2



/-! ## Part C, pathwise: lowering the first request of every clearing cycle -/

/-- Packing over the periods `a, ..., a + n - 1` with general requests. -/
noncomputable def l3Qg (m : ℕ) (d y : ℕ → ℝ) (a n : ℕ) : ℝ :=
  packing m n (fun i => d (a + i)) (fun i => y (a + i))

/-- Surplus of the window that starts at `a` with general requests. -/
noncomputable def l3Wg (m : ℕ) (d y : ℕ → ℝ) (a : ℕ) : ℝ :=
  y a - ∑ j ∈ Finset.range m, d (a + j)

theorem l3Qg_zero (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (a n : ℕ) (hn : n < m) :
    l3Qg m d y a n = 0 :=
  (packing_recursion m hm _).1 _ n hn

theorem l3Qg_last (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (a n : ℕ) (hn : m ≤ n) :
    l3Qg m d y a n =
      max (l3Qg m d y a (n - 1)) (l3Qg m d y a (n - m) + l3Wg m d y (a + (n - m))) := by
  unfold l3Qg
  rw [(packing_recursion m hm _).2.1 _ n hn]
  congr 2
  unfold windowSurplus l3Wg
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [add_assoc]

theorem l3Qg_first (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) :
    ∀ n a, m ≤ n → l3Qg m d y a n =
      max (l3Qg m d y (a + 1) (n - 1)) (l3Qg m d y (a + m) (n - m) + l3Wg m d y a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hn
  have hz := l3Qg_zero m hm d y
  have hl := l3Qg_last m hm d y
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
      exact l3_max_id _ _ _ _ _ _

theorem l3Qg_start_mono (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (b : ℕ) :
    ∀ j a, l3Qg m d y (a + j) (b - (a + j)) ≤ l3Qg m d y a (b - a) := by
  intro j
  induction j with
  | zero => intro a; simp
  | succ j ih =>
    intro a
    have h1 : l3Qg m d y (a + (j + 1)) (b - (a + (j + 1))) ≤
        l3Qg m d y (a + 1) (b - (a + 1)) := by
      have := ih (a + 1)
      rwa [show a + 1 + j = a + (j + 1) by omega] at this
    refine h1.trans ?_
    rcases Nat.lt_or_ge (b - a) m with hb | hb
    · rw [l3Qg_zero m hm d y a _ hb, l3Qg_zero m hm d y (a + 1) _ (by omega)]
    · rw [l3Qg_first m hm d y (b - a) a hb, show b - a - 1 = b - (a + 1) by omega]
      exact le_max_left _ _

/-- A demand at least every request splits the packing value. -/
theorem l3Qg_split (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (τ b : ℕ)
    (hτ : ∀ i, y i ≤ d τ) (hτb : τ < b) :
    ∀ r a, a + r = τ + 1 → l3Qg m d y a (b - a) =
      l3Qg m d y a (τ - a) + l3Qg m d y (τ + 1) (b - (τ + 1)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro a har
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have ha : a = τ + 1 := by omega
    subst ha
    rw [show τ - (τ + 1) = 0 by omega, l3Qg_zero m hm d y _ 0 (by omega), zero_add]
  · rcases Nat.lt_or_ge (b - a) m with hb | hb
    · rw [l3Qg_zero m hm d y a _ hb, l3Qg_zero m hm d y a (τ - a) (by omega),
        l3Qg_zero m hm d y (τ + 1) _ (by omega), add_zero]
    · have IH1 := ih (r - 1) (by omega) (a + 1) (by omega)
      rw [l3Qg_first m hm d y (b - a) a hb, show b - a - 1 = b - (a + 1) by omega, IH1]
      rcases Nat.lt_or_ge τ (a + m) with ham | ham
      · have hW : l3Wg m d y a ≤ 0 := by
          unfold l3Wg
          have hmem : τ - a ∈ Finset.range m := Finset.mem_range.2 (by omega)
          have h1 : d (a + (τ - a)) ≤ ∑ j ∈ Finset.range m, d (a + j) :=
            Finset.single_le_sum (fun j _ => hd (a + j)) hmem
          rw [show a + (τ - a) = τ by omega] at h1
          linarith [hτ a]
        have hQ : l3Qg m d y (a + m) (b - a - m) ≤ l3Qg m d y (τ + 1) (b - (τ + 1)) := by
          have := l3Qg_start_mono m hm d y b (a + m - (τ + 1)) (τ + 1)
          rw [show τ + 1 + (a + m - (τ + 1)) = a + m by omega] at this
          rwa [show b - a - m = b - (a + m) by omega]
        rw [l3Qg_zero m hm d y (a + 1) (τ - (a + 1)) (by omega),
          l3Qg_zero m hm d y a (τ - a) (by omega)]
        simp only [zero_add]
        exact max_eq_left (by linarith)
      · have IH2 := ih (r - m) (by omega) (a + m) (by omega)
        rw [show b - a - m = b - (a + m) by omega, IH2,
          l3Qg_first m hm d y (τ - a) a (by omega),
          show τ - a - 1 = τ - (a + 1) by omega, show τ - a - m = τ - (a + m) by omega,
          ← max_add_add_right]
        congr 1
        ring

theorem l3_packing_congr_y (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d y y' : ℕ → ℝ)
    (hy : ∀ k < n, y k = y' k) : packing m n d y = packing m n d y' := by
  have hW : ∀ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m d y i = ∑ i ∈ J, windowSurplus m d y' i := by
    intro J hJ
    refine Finset.sum_congr rfl (fun i hi => ?_)
    unfold windowSurplus
    rw [hy i (by have := hJ.1 i hi; omega)]
  unfold packing
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, hW J hJ⟩
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, (hW J hJ).symm⟩

theorem l3Qg_congr (m : ℕ) (hm : 1 ≤ m) (d y y' : ℕ → ℝ) (a n : ℕ)
    (hy : ∀ i < n, y (a + i) = y' (a + i)) : l3Qg m d y a n = l3Qg m d y' a n := by
  unfold l3Qg
  exact l3_packing_congr_y m hm n _ _ _ hy

theorem l3Qg_mono (m : ℕ) (hm : 1 ≤ m) (d y y' : ℕ → ℝ) (a n : ℕ) (hy : ∀ i, y i ≤ y' i) :
    l3Qg m d y a n ≤ l3Qg m d y' a n := by
  unfold l3Qg
  exact ((packing_recursion m hm _).2.2 n).2 (fun i => hy (a + i))

/-- Lowering the first request of a clearing cycle by `u` lowers the cycle's packing value by
`min u R₁`. -/
theorem l3_cycle_lower (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (z s u : ℝ)
    (hsz : s ≤ z) (hu : 0 ≤ u) (a τ : ℕ) (haτ : a ≤ τ) (hτ : z ≤ d τ)
    (hya : y a = s - u) (hyi : ∀ i, a < i → i < τ → y i = s) :
    l3Qg m d y a (τ - a) = l3Q m d s a (τ - a) -
      min u (reversedFirstExpiry m (τ - a + 1) (fun i => d (a + i)) s) := by
  have hsτ : s ≤ d τ := hsz.trans hτ
  have hR : reversedFirstExpiry m (τ - a + 1) (fun i => d (a + i)) s =
      l3Q m d s a (τ - a) - l3Q m d s (a + 1) (τ - (a + 1)) := by
    have s1 := l3_split m hm d hd s τ (τ + 1) hsτ (by omega) (τ + 1 - a) a (by omega)
    have s2 := l3_split m hm d hd s τ (τ + 1) hsτ (by omega) (τ - a) (a + 1) (by omega)
    rw [show τ + 1 - (τ + 1) = 0 by omega, l3_Q_zero m hm d s _ 0 (by omega), add_zero] at s1 s2
    have e1 : packing m (τ - a + 1) (fun i => d (a + i)) (fun _ => s) = l3Q m d s a (τ + 1 - a) := by
      unfold l3Q; rw [show τ - a + 1 = τ + 1 - a by omega]
    have e2 : packing m (τ - a + 1 - 1) (fun i => d (a + (i + 1))) (fun _ => s) =
        l3Q m d s (a + 1) (τ + 1 - (a + 1)) := by
      unfold l3Q
      rw [show τ - a + 1 - 1 = τ + 1 - (a + 1) by omega]
      congr 1
      funext i; congr 1; omega
    unfold reversedFirstExpiry
    rw [e1, e2, s1, s2]
  rw [hR]
  set L := τ - a with hL
  rcases Nat.lt_or_ge L m with hLm | hLm
  · rw [l3Qg_zero m hm d y a L hLm, l3_Q_zero m hm d s a L hLm,
      l3_Q_zero m hm d s (a + 1) _ (by omega), sub_zero, min_eq_right hu]
    ring
  · have c1 : l3Qg m d y (a + 1) (L - 1) = l3Q m d s (a + 1) (L - 1) := by
      rw [l3Qg_congr m hm d y (fun _ => s) (a + 1) (L - 1)
        (fun i hi => hyi _ (by omega) (by omega))]
      rfl
    have c2 : l3Qg m d y (a + m) (L - m) = l3Q m d s (a + m) (L - m) := by
      rw [l3Qg_congr m hm d y (fun _ => s) (a + m) (L - m)
        (fun i hi => hyi _ (by omega) (by omega))]
      rfl
    rw [l3Qg_first m hm d y L a hLm, l3_Q_first m hm d s L a hLm, c1, c2,
      show τ - (a + 1) = L - 1 by omega]
    have hW : l3Wg m d y a = l3W m d s a - u := by
      unfold l3Wg l3W; rw [hya]; ring
    rw [hW]
    set A := l3Q m d s (a + 1) (L - 1)
    set B := l3Q m d s (a + m) (L - m) + l3W m d s a
    have e : l3Q m d s (a + m) (L - m) + (l3W m d s a - u) = B - u := by
      simp only [B]; ring
    rw [e]
    rcases le_total B A with hBA | hBA
    · rw [max_eq_left hBA, max_eq_left (by linarith), sub_self, min_eq_right hu]; ring
    · rw [max_eq_right hBA]
      rcases le_total u (B - A) with huBA | huBA
      · rw [min_eq_left huBA, max_eq_right (by linarith)]
      · rw [min_eq_right huBA, max_eq_left (by linarith)]; ring

/-! ### The requests of the lowered policy -/

/-- Request `s - u` on date `0` and after every demand of at least `z`, and `s` otherwise. -/
noncomputable def l3req (z s u : ℝ) (d : ℕ → ℝ) (t : ℕ) : ℝ :=
  if t = 0 ∨ z ≤ d (t - 1) then s - u else s

/-- The saving term of date `t`: `min u R₁` on the first date of a clearing cycle. -/
noncomputable def l3term (m : ℕ) (z s u : ℝ) (d : ℕ → ℝ) (t : ℕ) : ℝ :=
  if t = 0 ∨ z ≤ d (t - 1) then
    min u (reversedFirstExpiry m (clearingLength d z t) (fun i => d (t + i)) s) else 0

theorem l3req_le (z s u : ℝ) (hu : 0 ≤ u) (d : ℕ → ℝ) (t : ℕ) : l3req z s u d t ≤ s := by
  unfold l3req; split_ifs <;> linarith

theorem l3req_nonneg (z s u : ℝ) (hu : 0 ≤ u) (hus : u ≤ s) (d : ℕ → ℝ) (t : ℕ) :
    0 ≤ l3req z s u d t := by
  unfold l3req; split_ifs <;> linarith

/-- Packing bound for the lowered policy, from a start date `a` on. -/
theorem l3_pack_lower_aux (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (z s u : ℝ)
    (hsz : s ≤ z) (hu : 0 ≤ u) (n : ℕ) :
    ∀ r a, n - a = r → (a = 0 ∨ z ≤ d (a - 1)) →
      l3Qg m d (l3req z s u d) a (n - a) ≤
        l3Q m d s a (n - a) - ∑ t ∈ Finset.Ico a n, l3term m z s u d t + u := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro a har hsta
  set y := l3req z s u d with hy
  have hyle : ∀ i, y i ≤ s := fun i => l3req_le z s u hu d i
  have hya : y a = s - u := by simp only [hy, l3req, if_pos hsta]
  by_cases hex : ∃ j, a + j < n ∧ z ≤ d (a + j)
  · classical
    set j := Nat.find hex with hjdef
    have hj : a + j < n ∧ z ≤ d (a + j) := Nat.find_spec hex
    have hjmin : ∀ i < j, d (a + i) < z := by
      intro i hi
      have := Nat.find_min hex hi
      push Not at this
      exact this (by omega)
    set τ := a + j with hτdef
    have hdτ : ∀ i, y i ≤ d τ := fun i => (hyle i).trans (hsz.trans hj.2)
    -- split both packings at `τ`
    have sp1 := l3Qg_split m hm d y hd τ n hdτ hj.1 (τ + 1 - a) a (by omega)
    have sp2 := l3_split m hm d hd s τ n (hsz.trans hj.2) hj.1 (τ + 1 - a) a (by omega)
    -- the cycle `a, …, τ`
    have hyi : ∀ i, a < i → i < τ → y i = s := by
      intro i hi1 hi2
      simp only [hy, l3req]
      rw [if_neg]
      push Not
      refine ⟨by omega, ?_⟩
      have := hjmin (i - 1 - a) (by omega)
      rwa [show a + (i - 1 - a) = i - 1 by omega] at this
    have cyc := l3_cycle_lower m hm d y hd z s u hsz hu a τ (by omega) hj.2 hya hyi
    have hCL : clearingLength d z a = τ - a + 1 := by
      rw [show τ - a + 1 = j + 1 by omega]
      exact (l3_CL_eq_succ_iff d z a j).2 ⟨hj.2, hjmin⟩
    -- the sum over the cycle
    have hsum : ∑ t ∈ Finset.Ico a n, l3term m z s u d t =
        min u (reversedFirstExpiry m (τ - a + 1) (fun i => d (a + i)) s) +
          ∑ t ∈ Finset.Ico (τ + 1) n, l3term m z s u d t := by
      rw [← Finset.sum_Ico_consecutive _ (show a ≤ τ + 1 by omega) (show τ + 1 ≤ n by omega),
        Finset.sum_eq_sum_Ico_succ_bot (show a < τ + 1 by omega)]
      have h0 : ∑ t ∈ Finset.Ico (a + 1) (τ + 1), l3term m z s u d t = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        rw [Finset.mem_Ico] at hi
        unfold l3term
        rw [if_neg]
        push Not
        refine ⟨by omega, ?_⟩
        have := hjmin (i - 1 - a) (by omega)
        rwa [show a + (i - 1 - a) = i - 1 by omega] at this
      rw [h0, add_zero]
      unfold l3term
      rw [if_pos hsta, hCL]
    -- the rest, by induction
    have IH := ih (n - (τ + 1)) (by omega) (τ + 1) rfl
      (Or.inr (by rw [show τ + 1 - 1 = τ by omega]; exact hj.2))
    rw [sp1, sp2, cyc, hsum]
    linarith
  · push Not at hex
    have hmono := l3Qg_mono m hm d y (fun _ => s) a (n - a) hyle
    have hsum : ∑ t ∈ Finset.Ico a n, l3term m z s u d t ≤ u := by
      rcases Nat.lt_or_ge a n with han | han
      · rw [Finset.sum_eq_sum_Ico_succ_bot han]
        have h0 : ∑ t ∈ Finset.Ico (a + 1) n, l3term m z s u d t = 0 := by
          refine Finset.sum_eq_zero (fun i hi => ?_)
          rw [Finset.mem_Ico] at hi
          unfold l3term
          rw [if_neg]
          push Not
          refine ⟨by omega, ?_⟩
          have := hex (i - 1 - a) (by omega)
          rwa [show a + (i - 1 - a) = i - 1 by omega] at this
        rw [h0, add_zero]
        unfold l3term
        rw [if_pos hsta]
        exact min_le_left _ _
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; exact hu
    have e : l3Qg m d (fun _ => s) a (n - a) = l3Q m d s a (n - a) := rfl
    linarith

/-- Pathwise: total expiry of the lowered policy is at most that of the fixed target, minus
the savings `min u R₁` of the cycles, plus `u`. -/
theorem l3_pack_lower (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (z s u : ℝ)
    (hsz : s ≤ z) (hu : 0 ≤ u) (n : ℕ) :
    packing m n d (l3req z s u d) ≤
      packing m n d (fun _ => s) - ∑ t ∈ Finset.range n, l3term m z s u d t + u := by
  have := l3_pack_lower_aux m hm d hd z s u hsz hu n n 0 (by omega) (Or.inl rfl)
  simp only [l3Qg, l3Q, Nat.sub_zero, zero_add, Finset.range_eq_Ico] at this ⊢
  exact this

/-- The stock after ordering under the lowered policy equals its request. -/
theorem l3_stock_req (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (z s u : ℝ)
    (hs : 0 ≤ s) (hsz : s ≤ z) (hu : 0 ≤ u) (hus : u ≤ s) (t : ℕ) :
    stockAfterOrder m d (l3req z s u d) t = l3req z s u d t := by
  set y := l3req z s u d with hy
  have hyle : ∀ i, y i ≤ s := fun i => l3req_le z s u hu d i
  rw [l3_stock_eq m hm]
  apply max_eq_right
  have hI : ∑ k ∈ Finset.range m, preInv m d y t k ≤ s := by
    have := l3_onhand_le m hm d y s hyle t
    rwa [max_eq_right hs] at this
  by_cases hst : t = 0 ∨ z ≤ d (t - 1)
  · have hyt : y t = s - u := by simp only [hy, l3req, if_pos hst]
    rw [hyt]
    cases t with
    | zero => simp [preInv]; linarith
    | succ t' =>
      have hz' : z ≤ d t' := by
        rcases hst with h0 | h1
        · omega
        · simpa using h1
      have hstock : stockAfterOrder m d y t' ≤ d t' :=
        ((l3_stock_bounds m hm d y s hs hyle t').2.trans hsz).trans hz'
      have hzero : ∀ k, preInv m d y (t' + 1) k = 0 := by
        intro k
        simp only [preInv, ageStock]
        split_ifs with hk
        · unfold leftover
          have hv : ∀ j, 0 ≤ postOrder m (preInv m d y t') (y t') j :=
            fun j => l3_postInv_nonneg m d y t' j
          have hpart : ∑ j ∈ Finset.range (k + 1 + 1), postOrder m (preInv m d y t') (y t') j ≤
              stockAfterOrder m d y t' := by
            show _ ≤ ∑ j ∈ Finset.range m, postInv m d y t' j
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
              (fun j _ _ => hv j)
          rw [max_eq_left (by linarith)]
          exact min_eq_right (hv _)
        · rfl
      rw [Finset.sum_eq_zero (fun k _ => hzero k)]
      linarith
  · have hyt : y t = s := by simp only [hy, l3req, if_neg hst]
    rw [hyt]
    exact hI



/-! ## Part C, expectations: the cost of the lowered policy -/

/-- The lowered policy: request `s - u` on date `0` and after every demand of at least `z`. -/
noncomputable def l3pol {μ : Measure ℝ} (S : DemandEnv μ) (z s u : ℝ) : Policy S where
  y := fun t ω => l3req z s u (fun k => S.D k ω) t
  adapted := fun t => by
    cases t with
    | zero =>
      have e : (fun ω => l3req z s u (fun k => S.D k ω) 0) = fun _ => s - u := by
        funext ω; simp [l3req]
      rw [e]; exact measurable_const
    | succ t' =>
      have e : (fun ω => l3req z s u (fun k => S.D k ω) (t' + 1)) =
          fun ω => if z ≤ S.D t' ω then s - u else s := by
        funext ω; simp [l3req]
      rw [e]
      exact Measurable.ite (measurableSet_le measurable_const (S.meas t')) measurable_const
        measurable_const

/-- Indicator of the start of a clearing cycle. -/
noncomputable def l3ind (z : ℝ) (d : ℕ → ℝ) (t : ℕ) : ℝ :=
  if t = 0 ∨ z ≤ d (t - 1) then 1 else 0

theorem l3ind_meas {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (t : ℕ) :
    Measurable[S.𝓕 t] (fun ω => l3ind z (fun k => S.D k ω) t) := by
  cases t with
  | zero =>
    have e : (fun ω => l3ind z (fun k => S.D k ω) 0) = fun _ => 1 := by
      funext ω; simp [l3ind]
    rw [e]; exact measurable_const
  | succ t' =>
    have e : (fun ω => l3ind z (fun k => S.D k ω) (t' + 1)) =
        fun ω => if z ≤ S.D t' ω then (1 : ℝ) else 0 := by
      funext ω; simp [l3ind]
    rw [e]
    exact Measurable.ite (measurableSet_le measurable_const (S.meas t')) measurable_const
      measurable_const

theorem l3ind_01 (z : ℝ) (d : ℕ → ℝ) (t : ℕ) : 0 ≤ l3ind z d t ∧ l3ind z d t ≤ 1 := by
  unfold l3ind; split_ifs <;> norm_num

/-- `P(start at t)`. -/
theorem l3_int_ind {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (z : ℝ) (t : ℕ) :
    ∫ ω, l3ind z (fun k => S.D k ω) t ∂S.P =
      if t = 0 then 1 else (μ (Set.Ici z)).toReal := by
  cases t with
  | zero => simp [l3ind]
  | succ t' =>
    have e : (fun ω => l3ind z (fun k => S.D k ω) (t' + 1)) =
        Set.indicator {ω | z ≤ S.D t' ω} 1 := by
      funext ω; simp [l3ind, Set.indicator_apply]
    rw [e, integral_indicator_one (measurableSet_le measurable_const (l3_D_meas S t')),
      measureReal_def, if_neg (by omega)]
    have := Measure.map_apply (μ := S.P) (l3_D_meas S t') (measurableSet_Ici (a := z))
    rw [S.law t'] at this
    rw [this]; rfl

theorem l3_int_ind_ge {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (z : ℝ)
    (t : ℕ) : (μ (Set.Ici z)).toReal ≤ ∫ ω, l3ind z (fun k => S.D k ω) t ∂S.P := by
  rw [l3_int_ind]
  split_ifs
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  · exact le_rfl

/-- The term of date `t` written with the indicator and the future demands. -/
theorem l3term_eq (m : ℕ) (z s u : ℝ) (d : ℕ → ℝ) (t : ℕ) :
    l3term m z s u d t = l3ind z d t * min u (l3Rc m z s (fun i => d (t + i))) := by
  unfold l3term l3ind l3Rc
  rw [l3_CL_shift]
  split_ifs <;> simp

/-- `E[term_t] = P(start at t) Φ(u)`. -/
theorem l3_int_term {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (m : ℕ)
    (hm : 1 ≤ m) (z s u : ℝ) (t : ℕ) :
    ∫ ω, l3term m z s u (fun k => S.D k ω) t ∂S.P =
      (∫ ω, l3ind z (fun k => S.D k ω) t ∂S.P) *
        ∫ x, min u (l3Rc m z s x) ∂(Measure.infinitePi (fun _ : ℕ => μ)) := by
  simp only [l3term_eq]
  set X : S.Ω → (ℕ → ℝ) := fun ω i => S.D (t + i) ω with hXdef
  have hXm : Measurable X := measurable_pi_lambda _ (fun i => l3_D_meas S (t + i))
  have hfm : Measurable (fun x : ℕ → ℝ => min u (l3Rc m z s x)) :=
    measurable_const.min (l3Rc_meas m hm z s)
  have hIF : Measurable[S.𝓕 t] (fun ω => l3ind z (fun k => S.D k ω) t) := l3ind_meas S z t
  have hI : Measurable (fun ω => l3ind z (fun k => S.D k ω) t) := hIF.mono (S.𝓕.le t) le_rfl
  have hind : IndepFun (fun ω => l3ind z (fun k => S.D k ω) t)
      (fun ω => min u (l3Rc m z s (X ω))) S.P := by
    have h1 : IndepFun X (fun ω => l3ind z (fun k => S.D k ω) t) S.P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right (l3_indep_future S t) hIF.comap_le
    exact (h1.comp hfm measurable_id).symm
  rw [hind.integral_fun_mul_eq_mul_integral hI.aestronglyMeasurable
    (hfm.comp hXm).aestronglyMeasurable]
  congr 1
  rw [← l3_law_shift S t]
  exact (integral_map hXm.aemeasurable hfm.aestronglyMeasurable).symm

/-- Holding and lost-sales cost of one period at stock `y`. -/
noncomputable def l3hs (h p y x : ℝ) : ℝ := h * max 0 (y - x) + p * max 0 (x - y)

theorem l3hs_meas (h p y : ℝ) : Measurable (fun x => l3hs h p y x) :=
  (measurable_const.mul (measurable_const.max (measurable_const.sub measurable_id))).add
    (measurable_const.mul (measurable_const.max (measurable_id.sub measurable_const)))

theorem l3hs_lip (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (y y' x : ℝ) :
    |l3hs h p y x - l3hs h p y' x| ≤ (h + p) * |y - y'| := by
  unfold l3hs
  have k1 := l3_max0_lip (y - x) (y' - x)
  have k2 := l3_max0_lip (x - y) (x - y')
  rw [show (y - x) - (y' - x) = y - y' by ring] at k1
  rw [show (x - y) - (x - y') = -(y - y') by ring, abs_neg] at k2
  have e : h * max 0 (y - x) + p * max 0 (x - y) - (h * max 0 (y' - x) + p * max 0 (x - y')) =
      h * (max 0 (y - x) - max 0 (y' - x)) + p * (max 0 (x - y) - max 0 (x - y')) := by ring
  rw [e]
  calc _ ≤ |h * (max 0 (y - x) - max 0 (y' - x))| + |p * (max 0 (x - y) - max 0 (x - y'))| :=
        abs_add_le _ _
    _ = h * |max 0 (y - x) - max 0 (y' - x)| + p * |max 0 (x - y) - max 0 (x - y')| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg hp]
    _ ≤ h * |y - y'| + p * |y - y'| := by gcongr
    _ = (h + p) * |y - y'| := by ring

theorem l3hs_int {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (S : DemandEnv μ) (h p y : ℝ) (t : ℕ) :
    Integrable (fun ω => l3hs h p y (S.D t ω)) S.P ∧
      ∫ ω, l3hs h p y (S.D t ω) ∂S.P = mismatch μ h p y := by
  have hi : Integrable (fun x => l3hs h p y x) (S.P.map (S.D t)) := by
    rw [S.law t]; exact l3_int_mis μ hint h p y
  refine ⟨hi.comp_measurable (l3_D_meas S t), ?_⟩
  rw [← integral_map (l3_D_meas S t).aemeasurable (l3hs_meas h p y).aestronglyMeasurable, S.law t]
  rfl

/-- `E[h (Y_t - D_t)⁺ + p (D_t - Y_t)⁺] = g(s) + P(start at t) (g(s - u) - g(s))`. -/
theorem l3_int_hs {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (S : DemandEnv μ) (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (z s u : ℝ) (t : ℕ) :
    Integrable (fun ω => l3hs h p (l3req z s u (fun k => S.D k ω) t) (S.D t ω)) S.P ∧
    ∫ ω, l3hs h p (l3req z s u (fun k => S.D k ω) t) (S.D t ω) ∂S.P =
      mismatch μ h p s +
        (∫ ω, l3ind z (fun k => S.D k ω) t ∂S.P) * (mismatch μ h p (s - u) - mismatch μ h p s) := by
  have hpt : ∀ ω, l3hs h p (l3req z s u (fun k => S.D k ω) t) (S.D t ω) =
      l3hs h p s (S.D t ω) + l3ind z (fun k => S.D k ω) t *
        (l3hs h p (s - u) (S.D t ω) - l3hs h p s (S.D t ω)) := by
    intro ω
    unfold l3req l3ind
    split_ifs <;> ring
  obtain ⟨i1, e1⟩ := l3hs_int hint S h p s t
  obtain ⟨i2, e2⟩ := l3hs_int hint S h p (s - u) t
  have hIF : Measurable[S.𝓕 t] (fun ω => l3ind z (fun k => S.D k ω) t) := l3ind_meas S z t
  have hI : Measurable (fun ω => l3ind z (fun k => S.D k ω) t) := hIF.mono (S.𝓕.le t) le_rfl
  have hdm : Measurable (fun ω => l3hs h p (s - u) (S.D t ω) - l3hs h p s (S.D t ω)) :=
    ((l3hs_meas h p (s - u)).comp (l3_D_meas S t)).sub ((l3hs_meas h p s).comp (l3_D_meas S t))
  have i3 : Integrable (fun ω => l3ind z (fun k => S.D k ω) t *
      (l3hs h p (s - u) (S.D t ω) - l3hs h p s (S.D t ω))) S.P := by
    refine Integrable.of_bound (hI.mul hdm).aestronglyMeasurable ((h + p) * |s - u - s|)
      (ae_of_all _ (fun ω => ?_))
    rw [Real.norm_eq_abs, abs_mul]
    have k1 := l3ind_01 z (fun k => S.D k ω) t
    have k2 := l3hs_lip h p hh hp (s - u) s (S.D t ω)
    have k3 : |l3ind z (fun k => S.D k ω) t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ 1 * ((h + p) * |s - u - s|) :=
          mul_le_mul k3 k2 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine ⟨(i1.add i3).congr (ae_of_all _ (fun ω => (hpt ω).symm)), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add i1 i3, e1]
  congr 1
  have hind : IndepFun (fun ω => l3ind z (fun k => S.D k ω) t)
      (fun ω => l3hs h p (s - u) (S.D t ω) - l3hs h p s (S.D t ω)) S.P := by
    have h1 : IndepFun (S.D t) (fun ω => l3ind z (fun k => S.D k ω) t) S.P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right (S.indep t) hIF.comap_le
    exact (h1.comp ((l3hs_meas h p (s - u)).sub (l3hs_meas h p s)) measurable_id).symm
  rw [hind.integral_fun_mul_eq_mul_integral hI.aestronglyMeasurable hdm.aestronglyMeasurable]
  congr 1
  rw [integral_sub i2 i1, e1, e2]

/-! ### The cost bound -/

theorem l3_term_bounds (m : ℕ) (hm : 1 ≤ m) (z s u : ℝ) (hu : 0 ≤ u) (d : ℕ → ℝ) (t : ℕ) :
    0 ≤ l3term m z s u d t ∧ l3term m z s u d t ≤ u := by
  rw [l3term_eq]
  have k1 := l3ind_01 z d t
  have k2 : 0 ≤ min u (l3Rc m z s (fun i => d (t + i))) :=
    le_min hu (l3_R_nonneg m hm _ _ _)
  have k3 : min u (l3Rc m z s (fun i => d (t + i))) ≤ u := min_le_left _ _
  constructor
  · exact mul_nonneg k1.1 k2
  · calc _ ≤ 1 * u := mul_le_mul k1.2 k3 k2 zero_le_one
      _ = u := one_mul u

theorem l3_term_meas {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) (z s u : ℝ)
    (t : ℕ) : Measurable (fun ω => l3term m z s u (fun k => S.D k ω) t) := by
  simp only [l3term_eq]
  have hXm : Measurable (fun ω i => S.D (t + i) ω) :=
    measurable_pi_lambda _ (fun i => l3_D_meas S (t + i))
  exact ((l3ind_meas S z t).mono (S.𝓕.le t) le_rfl).mul
    (measurable_const.min ((l3Rc_meas m hm z s).comp hXm))

theorem l3_lower_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (z s u : ℝ) (hs : 0 ≤ s) (hsz : s ≤ z) (hu : 0 ≤ u)
    (hus : u ≤ s) (n : ℕ) :
    ∃ Gi : ℝ, 0 ≤ Gi ∧
      ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
        (fun k => (l3pol S z s u).y k ω) t) ∂S.P ≤ ENNReal.ofReal Gi ∧
      Gi = ∑ t ∈ Finset.range n, (mismatch μ h p s +
          (∫ ω, l3ind z (fun k => S.D k ω) t ∂S.P) * (mismatch μ h p (s - u) - mismatch μ h p s)) +
        w * ((∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) -
          ∑ t ∈ Finset.range n, (∫ ω, l3ind z (fun k => S.D k ω) t ∂S.P) *
            (∫ x, min u (l3Rc m z s x) ∂(Measure.infinitePi (fun _ : ℕ => μ))) + u) := by
  set G : S.Ω → ℝ := fun ω =>
    ∑ t ∈ Finset.range n, l3hs h p (l3req z s u (fun k => S.D k ω) t) (S.D t ω) +
      w * (packing m n (fun k => S.D k ω) (fun _ => s) -
        ∑ t ∈ Finset.range n, l3term m z s u (fun k => S.D k ω) t + u) with hG
  have iHS : ∀ t, Integrable (fun ω => l3hs h p (l3req z s u (fun k => S.D k ω) t) (S.D t ω)) S.P :=
    fun t => (l3_int_hs hint S h p hh.le hp.le z s u t).1
  have iT : ∀ t, Integrable (fun ω => l3term m z s u (fun k => S.D k ω) t) S.P := by
    intro t
    refine Integrable.of_bound (l3_term_meas S m hm z s u t).aestronglyMeasurable u
      (ae_of_all _ (fun ω => ?_))
    have := l3_term_bounds m hm z s u hu (fun k => S.D k ω) t
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  have iP := l3_int_packing S hμ m hm n s
  have iG : Integrable G S.P :=
    (integrable_finsetSum _ (fun t _ => iHS t)).add
      (((iP.sub (integrable_finsetSum _ (fun t _ => iT t))).add (integrable_const u)).const_mul w)
  have hval : ∫ ω, G ω ∂S.P = ∑ t ∈ Finset.range n, (mismatch μ h p s +
          (∫ ω, l3ind z (fun k => S.D k ω) t ∂S.P) * (mismatch μ h p (s - u) - mismatch μ h p s)) +
        w * ((∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) -
          ∑ t ∈ Finset.range n, (∫ ω, l3ind z (fun k => S.D k ω) t ∂S.P) *
            (∫ x, min u (l3Rc m z s x) ∂(Measure.infinitePi (fun _ : ℕ => μ))) + u) := by
    have i1 : Integrable (fun ω => ∑ t ∈ Finset.range n,
        l3hs h p (l3req z s u (fun k => S.D k ω) t) (S.D t ω)) S.P :=
      integrable_finsetSum _ (fun t _ => iHS t)
    have i4 : Integrable (fun ω => ∑ t ∈ Finset.range n, l3term m z s u (fun k => S.D k ω) t) S.P :=
      integrable_finsetSum _ (fun t _ => iT t)
    have i3 : Integrable (fun ω => packing m n (fun k => S.D k ω) (fun _ => s) -
        ∑ t ∈ Finset.range n, l3term m z s u (fun k => S.D k ω) t) S.P := iP.sub i4
    have i5 : Integrable (fun ω => packing m n (fun k => S.D k ω) (fun _ => s) -
        ∑ t ∈ Finset.range n, l3term m z s u (fun k => S.D k ω) t + u) S.P :=
      i3.add (integrable_const u)
    have i2 : Integrable (fun ω => w * (packing m n (fun k => S.D k ω) (fun _ => s) -
        ∑ t ∈ Finset.range n, l3term m z s u (fun k => S.D k ω) t + u)) S.P := i5.const_mul w
    have a1 : ∫ ω, G ω ∂S.P = (∫ ω, ∑ t ∈ Finset.range n,
        l3hs h p (l3req z s u (fun k => S.D k ω) t) (S.D t ω) ∂S.P) +
        ∫ ω, w * (packing m n (fun k => S.D k ω) (fun _ => s) -
          ∑ t ∈ Finset.range n, l3term m z s u (fun k => S.D k ω) t + u) ∂S.P :=
      integral_add i1 i2
    have a2 : ∫ ω, w * (packing m n (fun k => S.D k ω) (fun _ => s) -
          ∑ t ∈ Finset.range n, l3term m z s u (fun k => S.D k ω) t + u) ∂S.P =
        w * ((∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) -
          ∑ t ∈ Finset.range n, (∫ ω, l3term m z s u (fun k => S.D k ω) t ∂S.P) + u) := by
      rw [integral_const_mul, integral_add i3 (integrable_const u), integral_sub iP i4,
        integral_finsetSum _ (fun t _ => iT t), integral_const, probReal_univ, one_smul]
    rw [a1, a2, integral_finsetSum _ (fun t _ => iHS t)]
    congr 1
    · exact Finset.sum_congr rfl (fun t _ => (l3_int_hs hint S h p hh.le hp.le z s u t).2)
    · congr 3
      exact Finset.sum_congr rfl (fun t _ => l3_int_term S m hm z s u t)
  -- pathwise comparison
  have hpath : ∀ᵐ ω ∂S.P, ∑ t ∈ Finset.range n, periodCost m h p w (fun k => S.D k ω)
      (fun k => (l3pol S z s u).y k ω) t ≤ G ω := by
    filter_upwards [l3_demand_nonneg hμ S] with ω hω
    set d := fun k => S.D k ω with hd
    have hy : (fun k => (l3pol S z s u).y k ω) = l3req z s u d := rfl
    rw [hy]
    have e1 : ∀ t, periodCost m h p w d (l3req z s u d) t =
        l3hs h p (l3req z s u d t) (d t) + w * expiry m d (l3req z s u d) t := by
      intro t
      unfold periodCost l3hs
      rw [l3_stock_req m hm d hω z s u hs hsz hu hus t]
    rw [Finset.sum_congr rfl (fun t _ => e1 t), Finset.sum_add_distrib, ← Finset.mul_sum,
      fifo_expiry_eq_packing m hm d _ hω (fun t => l3req_nonneg z s u hu hus d t) n]
    have := l3_pack_lower m hm d hω z s u hsz hu n
    simp only [hG]
    have := mul_le_mul_of_nonneg_left this hw
    linarith
  have hpc0 : ∀ ω t, 0 ≤ periodCost m h p w (fun k => S.D k ω) (fun k => (l3pol S z s u).y k ω) t := by
    intro ω t
    unfold periodCost
    exact add_nonneg (add_nonneg (mul_nonneg hh.le (le_max_left _ _))
      (mul_nonneg hp.le (le_max_left _ _))) (mul_nonneg hw (l3_expiry_nonneg m _ _ t))
  have hG0 : 0 ≤ᵐ[S.P] G := by
    filter_upwards [hpath] with ω hω
    exact (Finset.sum_nonneg (fun t _ => hpc0 ω t)).trans hω
  refine ⟨∫ ω, G ω ∂S.P, integral_nonneg_of_ae hG0, ?_, hval⟩
  calc ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
        (fun k => (l3pol S z s u).y k ω) t) ∂S.P
      = ∫⁻ ω, ENNReal.ofReal (∑ t ∈ Finset.range n, periodCost m h p w (fun k => S.D k ω)
        (fun k => (l3pol S z s u).y k ω) t) ∂S.P := by
        refine lintegral_congr (fun ω => ?_)
        rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => hpc0 ω t)]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (G ω) ∂S.P :=
        lintegral_mono_ae (hpath.mono (fun ω hω => ENNReal.ofReal_le_ofReal hω))
    _ = ENNReal.ofReal (∫ ω, G ω ∂S.P) := (ofReal_integral_eq_lintegral_ofReal iG hG0).symm

/-! ### Optimality of a fixed target forbids a saving from lowering the first order -/

theorem l3_alpha_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) : 0 < (μ (Set.Ici (nvTarget μ h p))).toReal := by
  have h1 := l3_Iio_le μ hμ h p hh hp
  have h2 : (μ (Set.Iio (nvTarget μ h p))).toReal + (μ (Set.Ici (nvTarget μ h p))).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measure_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici, Set.Iio_union_Ici,
      measure_univ, ENNReal.toReal_one]
  have h3 : p / (p + h) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

/-- `Ψ_s(u) ≤ 0`: `w E min(u, R₁) ≤ g(s - u) - g(s)` when the fixed target `s` is optimal. -/
theorem l3_psi {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ)))
    (s : ℝ) (hs : 0 ≤ s) (hsz : s ≤ nvTarget μ h p)
    (hopt : avgCost S m h p w (fun _ _ => s) = optCost μ m h p w) (u : ℝ) (hu : 0 ≤ u)
    (hus : u ≤ s) :
    w * ∫ x, min u (l3Rc m (nvTarget μ h p) s x) ∂(Measure.infinitePi (fun _ : ℕ => μ)) ≤
      mismatch μ h p (s - u) - mismatch μ h p s := by
  set z := nvTarget μ h p with hzdef
  set Φ := ∫ x, min u (l3Rc m z s x) ∂(Measure.infinitePi (fun _ : ℕ => μ)) with hΦ
  by_contra hcon
  push Not at hcon
  set Ψ := w * Φ - (mismatch μ h p (s - u) - mismatch μ h p s) with hΨ
  have hΨ0 : 0 < Ψ := by linarith
  set α := (μ (Set.Ici z)).toReal with hα
  have hα0 : 0 < α := l3_alpha_pos μ hμ h p hh hp
  set a : ℕ → ℝ := fun n => mismatch μ h p s - α * Ψ +
      w * ((∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) / n) + (w * u) * (n : ℝ)⁻¹
    with ha
  have hlim : Tendsto a atTop (𝓝 (mismatch μ h p s - α * Ψ + w * W s + w * u * 0)) :=
    ((tendsto_const_nhds (x := mismatch μ h p s - α * Ψ)).add ((hW s hs).const_mul w)).add
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (w * u))
  rw [mul_zero, add_zero] at hlim
  have hbound : ∀ n : ℕ, 1 ≤ n → ∃ Gi : ℝ, 0 ≤ Gi ∧
      (n : ℝ≥0∞)⁻¹ * ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w
        (fun k => S.D k ω) (fun k => (l3pol S z s u).y k ω) t) ∂S.P ≤ ENNReal.ofReal (a n) ∧
      Gi / n ≤ a n := by
    intro n hn
    obtain ⟨Gi, hG0, hle, hGi⟩ :=
      l3_lower_bound hμ hint m hm h p w hh hp hw S z s u hs hsz hu hus n
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hGa : Gi / n ≤ a n := by
      have hI : ∀ t, α ≤ ∫ ω, l3ind z (fun k => S.D k ω) t ∂S.P := fun t => l3_int_ind_ge S z t
      have hsumI : (n : ℝ) * α ≤ ∑ t ∈ Finset.range n, ∫ ω, l3ind z (fun k => S.D k ω) t ∂S.P := by
        have := Finset.sum_le_sum (fun t (_ : t ∈ Finset.range n) => hI t)
        rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      have hGi' : Gi = n * mismatch μ h p s +
          w * (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) + w * u -
          (∑ t ∈ Finset.range n, ∫ ω, l3ind z (fun k => S.D k ω) t ∂S.P) * Ψ := by
        rw [hGi, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_mul, ← Finset.sum_mul]
        simp only [hΨ]; ring
      rw [div_le_iff₀ hnpos]
      have e : a n * n = n * mismatch μ h p s - n * α * Ψ +
          w * (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) + w * u := by
        simp only [ha]; field_simp
      rw [e, hGi']
      have := mul_le_mul_of_nonneg_right hsumI hΨ0.le
      linarith
    refine ⟨Gi, hG0, ?_, hGa⟩
    calc (n : ℝ≥0∞)⁻¹ * ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w
          (fun k => S.D k ω) (fun k => (l3pol S z s u).y k ω) t) ∂S.P
        ≤ (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal Gi := mul_le_mul_right hle _
      _ = ENNReal.ofReal (Gi / n) := by
          rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hnpos.le),
            ENNReal.ofReal_inv_of_pos hnpos, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (a n) := ENNReal.ofReal_le_ofReal hGa
  have hle : avgCost S m h p w (l3pol S z s u).y ≤
      ENNReal.ofReal (mismatch μ h p s - α * Ψ + w * W s) := by
    unfold avgCost
    rw [← (ENNReal.tendsto_ofReal hlim).limsup_eq]
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hbound n hn).choose_spec.2.1
  have hL0 : 0 ≤ mismatch μ h p s - α * Ψ + w * W s := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨Gi, hG0, -, hGa⟩ := hbound n hn
    exact (div_nonneg hG0 (Nat.cast_nonneg n)).trans hGa
  have h1 := (l3_opt_le S m h p w (l3pol S z s u)).trans hle
  rw [← hopt, l3_avg_const hμ hint m hm h p w hh hp hw S S W hW s hs] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff hL0).1 h1
  have := mul_pos hα0 hΨ0
  linarith

/-- The second condition for `s > 0`, with `P(R₁ > 0)` in place of `b(s)`. -/
theorem l3_cond2_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ)))
    (s : ℝ) (hs : 0 < s) (hsz : s ≤ nvTarget μ h p)
    (hopt : avgCost S m h p w (fun _ _ => s) = optCost μ m h p w) :
    w * (Measure.infinitePi (fun _ : ℕ => μ) {x | 0 < l3Rc m (nvTarget μ h p) s x}).toReal ≤
      p - (p + h) * (μ (Set.Iio s)).toReal := by
  set z := nvTarget μ h p with hzdef
  set ν := Measure.infinitePi (fun _ : ℕ => μ) with hν
  set uk : ℕ → ℝ := fun k => s / ((k : ℝ) + 2) with huk
  have huk0 : ∀ k, 0 < uk k := fun k => div_pos hs (by positivity)
  have hukle : ∀ k, uk k ≤ s := fun k => by
    simp only [huk]
    rw [div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hRm := l3Rc_meas m hm z s
  have key : ∀ k, w * (ν {x | uk k ≤ l3Rc m z s x}).toReal ≤
      p - (p + h) * (μ (Set.Iic (s - uk k))).toReal := by
    intro k
    set u := uk k with hu
    have hψ := l3_psi hμ hint m hm h p w hh hp hw S W hW s hs.le hsz hopt u (huk0 k).le (hukle k)
    have hmeas : MeasurableSet {x | u ≤ l3Rc m z s x} := measurableSet_le measurable_const hRm
    have hΦ : u * (ν {x | u ≤ l3Rc m z s x}).toReal ≤ ∫ x, min u (l3Rc m z s x) ∂ν := by
      have e : u * (ν {x | u ≤ l3Rc m z s x}).toReal =
          ∫ x, Set.indicator {x | u ≤ l3Rc m z s x} (fun _ => u) x ∂ν := by
        rw [integral_indicator_const _ hmeas, smul_eq_mul, measureReal_def, mul_comm]
      rw [e]
      refine integral_mono ((integrable_const u).indicator hmeas) ?_ (fun x => ?_)
      · refine Integrable.of_bound (measurable_const.min hRm).aestronglyMeasurable u
          (ae_of_all _ (fun x => ?_))
        have h0 : 0 ≤ min u (l3Rc m z s x) :=
          le_min (show (0 : ℝ) ≤ u from (huk0 k).le) (show 0 ≤ l3Rc m z s x from l3_R_nonneg m hm _ _ _)
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact min_le_left _ _
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs with hx
        · exact (min_eq_left hx).symm.le
        · exact le_min (show (0 : ℝ) ≤ u from (huk0 k).le)
            (show 0 ≤ l3Rc m z s x from l3_R_nonneg m hm _ _ _)
    have hg : mismatch μ h p (s - u) - mismatch μ h p s ≤
        u * (p - (p + h) * (μ (Set.Iic (s - u))).toReal) := by
      have := l3_g_sub μ hint h p hh.le hp.le (s - u) s
      rw [show s - (s - u) = u by ring] at this
      nlinarith
    have h3 : u * (w * (ν {x | u ≤ l3Rc m z s x}).toReal) ≤
        u * (p - (p + h) * (μ (Set.Iic (s - u))).toReal) := by
      have := mul_le_mul_of_nonneg_left hΦ hw
      nlinarith
    exact le_of_mul_le_mul_left h3 (huk0 k)
  have hA : Tendsto (fun k => (ν {x | uk k ≤ l3Rc m z s x}).toReal) atTop
      (𝓝 (ν {x | 0 < l3Rc m z s x}).toReal) := by
    have hmono : Monotone (fun k => {x | uk k ≤ l3Rc m z s x}) := by
      intro k l hkl x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      refine le_trans ?_ hx
      simp only [huk]
      have : (k : ℝ) ≤ l := by exact_mod_cast hkl
      exact div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)
    have hU : (⋃ k, {x | uk k ≤ l3Rc m z s x}) = {x | 0 < l3Rc m z s x} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hk⟩; exact lt_of_lt_of_le (huk0 k) hk
      · intro hx
        obtain ⟨k, hk⟩ := exists_nat_gt (s / l3Rc m z s x)
        refine ⟨k, ?_⟩
        simp only [huk]
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hx] at hk
        have : (0 : ℝ) ≤ l3Rc m z s x := hx.le
        nlinarith
    have := tendsto_measure_iUnion_atTop (μ := ν) hmono
    rw [hU] at this
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
  have hB : Tendsto (fun k => (μ (Set.Iic (s - uk k))).toReal) atTop
      (𝓝 (μ (Set.Iio s)).toReal) := by
    have hmono : Monotone (fun k => Set.Iic (s - uk k)) := by
      intro k l hkl
      apply Set.Iic_subset_Iic.2
      simp only [huk]
      have : (k : ℝ) ≤ l := by exact_mod_cast hkl
      have := div_le_div_of_nonneg_left hs.le (by positivity : (0 : ℝ) < (k : ℝ) + 2)
        (by linarith : (k : ℝ) + 2 ≤ (l : ℝ) + 2)
      linarith
    have hU : (⋃ k, Set.Iic (s - uk k)) = Set.Iio s := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
      constructor
      · rintro ⟨k, hk⟩; linarith [huk0 k]
      · intro hy
        obtain ⟨k, hk⟩ := exists_nat_gt (s / (s - y))
        refine ⟨k, ?_⟩
        simp only [huk]
        have hsy : 0 < s - y := by linarith
        rw [div_lt_iff₀ hsy] at hk
        have h2 : s / ((k : ℝ) + 2) ≤ s - y := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith
    have := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hU] at this
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
  exact le_of_tendsto_of_tendsto' (hA.const_mul w)
    (tendsto_const_nhds.sub (hB.const_mul (p + h))) key



/-! ## Part D: marks of a clearing cycle -/

/-- Mark of the first date of the clearing cycle at the start of `x`. -/
noncomputable def l3Mk (m : ℕ) (z σ : ℝ) (x : ℕ → ℝ) : ℝ :=
  reversedFirstMark m (clearingLength x z 0) x σ z

/-- Marks are right continuous in the level below `z`. -/
theorem l3_mark_rc (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (x : ℕ → ℝ) (s z : ℝ) (hsz : s < z) :
    ∀ᶠ σ in 𝓝[>] s, reversedFirstMark m n x σ z = reversedFirstMark m n x s z := by
  have hf := (l3_mark_facts m hm n x s).2
  set c := reversedFirstMark m n x s (s + 1) with hcdef
  have hc : reversedFirstMark m n x s z = c := by
    rw [hcdef]; unfold reversedFirstMark; rw [if_pos hsz, if_pos (lt_add_one s)]
  obtain ⟨b, hb, hbsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hf
  have hb' : s < b := hb
  filter_upwards [Ioo_mem_nhdsGT (lt_min hb' hsz)] with σ hσ
  have hσz : σ < z := lt_of_lt_of_le hσ.2 (min_le_right _ _)
  have hσb : σ < b := lt_of_lt_of_le hσ.2 (min_le_left _ _)
  rw [hc]
  have e : reversedFirstMark m n x σ z = derivWithin (reversedFirstExpiry m n x) (Set.Ici σ) σ := by
    unfold reversedFirstMark; rw [if_pos hσz]
  rw [e]
  apply l3_deriv_eq
  filter_upwards [Ico_mem_nhdsGE hσb] with σ' hσ'
  have h1 := hbsub ⟨(le_of_lt hσ.1).trans hσ'.1, hσ'.2⟩
  have h2 := hbsub ⟨le_of_lt hσ.1, hσb⟩
  simp only [Set.mem_ofPred_eq] at h1 h2
  rw [h1, h2]; ring

theorem l3Mk_meas (m : ℕ) (hm : 1 ≤ m) (z σ : ℝ) : Measurable (fun x => l3Mk m z σ x) := by
  have h := (l3_mark_meas m hm z (fun x => clearingLength x z 0) (l3_N_meas z)).comp
    (measurable_id.prodMk (measurable_const (a := σ)))
  exact h

theorem l3Mk_01 (m : ℕ) (hm : 1 ≤ m) (z σ : ℝ) (x : ℕ → ℝ) :
    l3Mk m z σ x = 0 ∨ l3Mk m z σ x = 1 :=
  l3_mark01 m hm _ x σ z

/-- The mean mark is right continuous below `z`. -/
theorem l3_mbar_rc {μ : Measure ℝ} [IsProbabilityMeasure μ] (m : ℕ) (hm : 1 ≤ m) (z s : ℝ)
    (hsz : s < z) (σ : ℕ → ℝ) (hσ : Tendsto σ atTop (𝓝[>] s)) :
    Tendsto (fun j => ∫ x, l3Mk m z (σ j) x ∂(Measure.infinitePi (fun _ : ℕ => μ))) atTop
      (𝓝 (∫ x, l3Mk m z s x ∂(Measure.infinitePi (fun _ : ℕ => μ)))) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun j => (l3Mk_meas m hm z (σ j)).aestronglyMeasurable) (integrable_const 1)
    (fun j => ae_of_all _ (fun x => ?_)) (ae_of_all _ (fun x => ?_))
  · rcases l3Mk_01 m hm z (σ j) x with h | h <;> rw [h] <;> norm_num
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hσ.eventually (l3_mark_rc m hm (clearingLength x z 0) x s z hsz)] with j hj
    exact hj.symm

/-- The right derivative of `W` below `z` is at most the mean mark. -/
theorem l3_d_le_mbar {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (m : ℕ) (hm : 1 ≤ m) (S : DemandEnv μ) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ)))
    (z : ℝ) (hq : (μ (Set.Iio z)).toReal < 1) (s : ℝ) (hs : 0 ≤ s) (hsz : s < z) (d : ℝ)
    (hd : HasDerivWithinAt W d (Set.Ici s) s) :
    d ≤ ∫ x, l3Mk m z s x ∂(Measure.infinitePi (fun _ : ℕ => μ)) := by
  set σ : ℕ → ℝ := fun j => s + 1 / ((j : ℝ) + 1) with hσdef
  have hσ : Tendsto σ atTop (𝓝[>] s) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add s
      rw [hσdef]; simpa using this
    · exact Eventually.of_forall (fun j => by
        have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
        simp only [Set.mem_Ioi, hσdef]; linarith)
  have hsl : Tendsto (fun j => slope W s (σ j)) atTop (𝓝 d) := by
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope] at hd
    have e : Set.Ioi s \ {s} = Set.Ioi s := Set.sdiff_singleton_eq_self (lt_irrefl s)
    rw [e] at hd
    exact hd.comp hσ
  have hlim := l3_mbar_rc (μ := μ) m hm z s hsz σ hσ
  refine le_of_tendsto_of_tendsto hsl hlim ?_
  have hev : ∀ᶠ j in atTop, σ j < z := by
    have : Tendsto σ atTop (𝓝 s) := tendsto_nhdsWithin_iff.1 hσ |>.1
    exact this.eventually (gt_mem_nhds hsz)
  filter_upwards [hev] with j hj
  have hj1 : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  have hpos : 0 < σ j - s := by simp only [hσdef]; linarith
  have hsub := l3_W_sub S hμ m hm W hW z hq (σ j) s (by simp only [hσdef]; linarith) hj.le hs
    hsz.le
  rw [slope_def_field, div_le_iff₀ hpos]
  exact hsub

/-- `∫ M = P(M = 1)`. -/
theorem l3_int_Mk {μ : Measure ℝ} [IsProbabilityMeasure μ] (m : ℕ) (hm : 1 ≤ m) (z s : ℝ) :
    ∫ x, l3Mk m z s x ∂(Measure.infinitePi (fun _ : ℕ => μ)) =
      (Measure.infinitePi (fun _ : ℕ => μ) {x | l3Mk m z s x = 1}).toReal := by
  have hmeas : MeasurableSet {x : ℕ → ℝ | l3Mk m z s x = 1} :=
    measurableSet_eq_fun (l3Mk_meas m hm z s) measurable_const
  have e : (fun x => l3Mk m z s x) = Set.indicator {x | l3Mk m z s x = 1} 1 := by
    funext x
    rcases l3Mk_01 m hm z s x with h | h
    · rw [Set.indicator_of_notMem (by simp [h]), h]
    · rw [Set.indicator_of_mem (by simp [h]), h]; rfl
  rw [e, integral_indicator_one hmeas, measureReal_def]



/-! ## Part D: ties have probability zero, and marks need small demands -/

theorem l3_R_shift (m : ℕ) (x : ℕ → ℝ) (L t : ℕ) (σ : ℝ) :
    l3R m (L + 1) x (t + 1) σ = l3R m L (fun i => x (i + 1)) t σ := by
  unfold l3R l3Q
  have e1 : L + 1 - (t + 1) = L - t := by omega
  have e2 : L + 1 - (t + 1 + 1) = L - (t + 1) := by omega
  rw [e1, e2]
  have f1 : (fun i => x (t + 1 + i)) = (fun i => (fun i => x (i + 1)) (t + i)) := by
    funext i; simp only; congr 1; omega
  have f2 : (fun i => x (t + 1 + 1 + i)) = (fun i => (fun i => x (i + 1)) (t + 1 + i)) := by
    funext i; simp only; congr 1; omega
  rw [f1, f2]

/-- The first-date expiry of a cycle is the first reversed increment. -/
theorem l3_rfe_R0 (m n : ℕ) (x : ℕ → ℝ) : reversedFirstExpiry m n x = l3R m n x 0 := by
  have h := l3_R_eq m n x 0
  simp only [Nat.sub_zero, zero_add] at h
  exact h

/-- Facts about a mark equal to one at `s < z`: the cycle is long enough and the inner value of
the first date is nonnegative. -/
theorem l3_mark_one (m : ℕ) (hm : 1 ≤ m) (z s : ℝ) (hsz : s < z) (x : ℕ → ℝ)
    (h1 : l3Mk m z s x = 1) :
    m ≤ clearingLength x z 0 ∧
      0 ≤ s - ∑ j ∈ Finset.range m, x (0 + j) -
        ∑ j ∈ Finset.Ico (0 + 1) (0 + m), l3R m (clearingLength x z 0) x j s := by
  set N := clearingLength x z 0 with hN
  have hM : l3Mk m z s x = derivWithin (l3R m N x 0) (Set.Ici s) s := by
    unfold l3Mk reversedFirstMark
    rw [if_pos hsz, l3_rfe_R0]
  have hmN : m ≤ N := by
    by_contra hc
    push Not at hc
    have hz : l3R m N x 0 = fun _ => 0 := funext (fun σ => l3_R_out m N hm x 0 (by omega) σ)
    rw [hM, hz] at h1
    simp at h1
  refine ⟨hmN, ?_⟩
  have hmk := l3_marks m N hm (l3R m N x) (fun t => ∑ j ∈ Finset.range m, x (t + j)) s
    (fun t => derivWithin (l3R m N x t) (Set.Ici s) s) (fun t => rfl)
    (fun t ht σ => l3_R_out m N hm x t ht σ) (fun t ht σ => l3_R_in m N hm x t ht σ)
    (N - 0) 0 rfl
  exact (hmk.2.2 (by rw [← hM]; exact h1)).1

/-- On a tie (mark one, no expiry) the first demand is a function of the later ones. -/
theorem l3_tie (m : ℕ) (hm2 : 2 ≤ m) (z s : ℝ) (hsz : s < z) (x : ℕ → ℝ)
    (h1 : l3Mk m z s x = 1) (h0 : l3Rc m z s x ≤ 0) :
    x 0 = s - ∑ i ∈ Finset.range (m - 1), x (i + 1) -
      ∑ i ∈ Finset.range (m - 1),
        l3R m (clearingLength (fun i => x (i + 1)) z 0) (fun i => x (i + 1)) i s := by
  have hm : 1 ≤ m := by omega
  obtain ⟨hmN, hin⟩ := l3_mark_one m hm z s hsz x h1
  set N := clearingLength x z 0 with hN
  have hRc : l3Rc m z s x = max 0 (s - ∑ j ∈ Finset.range m, x (0 + j) -
      ∑ j ∈ Finset.Ico (0 + 1) (0 + m), l3R m N x j s) := by
    unfold l3Rc
    rw [l3_rfe_R0, l3_R_in m N hm x 0 (by omega) s]
  have hinner : s - ∑ j ∈ Finset.range m, x (0 + j) -
      ∑ j ∈ Finset.Ico (0 + 1) (0 + m), l3R m N x j s = 0 := by
    have := le_max_right 0 (s - ∑ j ∈ Finset.range m, x (0 + j) -
      ∑ j ∈ Finset.Ico (0 + 1) (0 + m), l3R m N x j s)
    rw [← hRc] at this
    linarith
  -- the cycle of the tail
  have hN0 : N ≠ 0 := by omega
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hMs := (l3_CL_eq_succ_iff x z 0 M).1 (by rw [← hN, hM])
  have hM1 : 1 ≤ M := by omega
  have hNt : clearingLength (fun i => x (i + 1)) z 0 = M := by
    obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [hM']
    refine (l3_CL_eq_succ_iff _ z 0 M').2 ⟨?_, fun i hi => ?_⟩
    · have := hMs.1
      simp only [zero_add] at this ⊢
      rwa [hM'] at this
    · have := hMs.2 (i + 1) (by omega)
      simp only [zero_add] at this ⊢
      exact this
  have hsum1 : ∑ j ∈ Finset.range m, x (0 + j) = x 0 + ∑ i ∈ Finset.range (m - 1), x (i + 1) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ', show m' + 1 - 1 = m' by omega]
    simp only [zero_add]
    ring
  have hsum2 : ∑ j ∈ Finset.Ico (0 + 1) (0 + m), l3R m N x j s =
      ∑ i ∈ Finset.range (m - 1), l3R m M (fun i => x (i + 1)) i s := by
    rw [Finset.sum_Ico_eq_sum_range, show 0 + m - (0 + 1) = m - 1 by omega]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hM, show 0 + 1 + i = i + 1 by omega, l3_R_shift]
  rw [hsum1, hsum2] at hinner
  rw [hNt]
  linarith

theorem l3R_meas2 (m : ℕ) (hm : 1 ≤ m) (i : ℕ) (σ : ℝ) :
    Measurable (fun r : ℕ × (ℕ → ℝ) => l3R m r.1 r.2 i σ) := by
  refine measurable_from_prod_countable_right (fun L => ?_)
  have e : (fun y : ℕ → ℝ => l3R m L y i σ) =
      fun y => reversedFirstExpiry m (L - i) (fun k => y (i + k)) σ := by
    funext y; rw [l3_R_eq]
  simp only
  rw [e]
  have hsh : Measurable (fun y : ℕ → ℝ => fun k => y (i + k)) :=
    measurable_pi_lambda _ (fun k => measurable_pi_apply (i + k))
  have h := (l3_RFE_meas m hm (L - i)).comp (hsh.prodMk (measurable_const (a := σ)))
  exact h

/-- The function of the later demands that a tie pins the first demand to. -/
noncomputable def l3tieF (m : ℕ) (z s : ℝ) (y : ℕ → ℝ) : ℝ :=
  s - ∑ i ∈ Finset.range (m - 1), y i -
    ∑ i ∈ Finset.range (m - 1), l3R m (clearingLength y z 0) y i s

theorem l3tieF_meas (m : ℕ) (hm : 1 ≤ m) (z s : ℝ) : Measurable (l3tieF m z s) := by
  unfold l3tieF
  refine (measurable_const.sub (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))).sub
    (Finset.measurable_sum _ (fun i _ => ?_))
  exact (l3R_meas2 m hm i s).comp ((l3_N_meas z).prodMk measurable_id)

/-- With a continuous demand law, the first demand equals a measurable function of the later
demands with probability zero. -/
theorem l3_null_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hcont : ∀ a, μ {a} = 0)
    (S : DemandEnv μ) (f : (ℕ → ℝ) → ℝ) (hf : Measurable f) :
    Measure.infinitePi (fun _ : ℕ => μ) {x | x 0 = f (fun i => x (i + 1))} = 0 := by
  have htail : Measurable (fun x : ℕ → ℝ => fun i => x (i + 1)) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply (i + 1))
  have hA : MeasurableSet {x : ℕ → ℝ | x 0 = f (fun i => x (i + 1))} :=
    measurableSet_eq_fun (measurable_pi_apply 0) (hf.comp htail)
  have hX : Measurable (fun ω i => S.D (0 + i) ω) :=
    measurable_pi_lambda _ (fun i => l3_D_meas S (0 + i))
  set T : S.Ω → (ℕ → ℝ) := fun ω i => S.D (1 + i) ω with hT
  have hTm : Measurable T := measurable_pi_lambda _ (fun i => l3_D_meas S (1 + i))
  have hD0 : Measurable (S.D 0) := l3_D_meas S 0
  have hind : IndepFun (S.D 0) T S.P := by
    rw [IndepFun_iff_Indep]
    exact (indep_of_indep_of_le_right (l3_indep_future S 1)
      ((S.meas 0).comap_le.trans (by simp))).symm
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hD0.aemeasurable hTm.aemeasurable).1 hind
  rw [S.law 0, l3_law_shift S 1] at hmap
  set B : Set (ℝ × (ℕ → ℝ)) := {q | q.1 = f q.2} with hB
  have hBm : MeasurableSet B := measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)
  rw [← l3_law_shift S 0, Measure.map_apply hX hA]
  have hpre : (fun ω i => S.D (0 + i) ω) ⁻¹' {x : ℕ → ℝ | x 0 = f (fun i => x (i + 1))} =
      (fun ω => (S.D 0 ω, T ω)) ⁻¹' B := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hB, hT, zero_add]
    constructor
    · intro h; rw [h]; congr 1; funext i; congr 1; omega
    · intro h; rw [h]; congr 1; funext i; congr 1; omega
  rw [hpre, ← Measure.map_apply (hD0.prodMk hTm) hBm, hmap,
    Measure.prod_apply_symm hBm]
  have hz : ∀ y : ℕ → ℝ, μ ((fun a => (a, y)) ⁻¹' B) = 0 := by
    intro y
    have e : (fun a => (a, y)) ⁻¹' B = {f y} := by
      ext a; simp [hB]
    rw [e, hcont]
  simp only [hz, lintegral_zero]



/-! ## Part D: positive expiry without a mark, and the second part of the lemma -/

/-- Ties have probability zero. -/
theorem l3_tie_null {μ : Measure ℝ} [IsProbabilityMeasure μ] (hcont : ∀ a, μ {a} = 0)
    (S : DemandEnv μ) (m : ℕ) (hm2 : 2 ≤ m) (z s : ℝ) (hsz : s < z) :
    Measure.infinitePi (fun _ : ℕ => μ) {x | l3Mk m z s x = 1 ∧ l3Rc m z s x ≤ 0} = 0 := by
  refine measure_mono_null (fun x hx => ?_)
    (l3_null_eq hcont S (l3tieF m z s) (l3tieF_meas m (by omega) z s))
  show x 0 = l3tieF m z s (fun i => x (i + 1))
  unfold l3tieF
  exact l3_tie m hm2 z s hsz x hx.1 hx.2

/-- A mark needs a demand of at most `s / m` among the first `m`. -/
theorem l3_mark_small (m : ℕ) (hm : 1 ≤ m) (z s : ℝ) (hsz : s < z) (x : ℕ → ℝ)
    (h1 : l3Mk m z s x = 1) : ∃ j < m, x j ≤ s / m := by
  obtain ⟨hmN, hin⟩ := l3_mark_one m hm z s hsz x h1
  have hR : 0 ≤ ∑ j ∈ Finset.Ico (0 + 1) (0 + m), l3R m (clearingLength x z 0) x j s :=
    Finset.sum_nonneg (fun j _ => l3_R_all_nonneg m _ hm x j s)
  have hZ : ∑ j ∈ Finset.range m, x (0 + j) ≤ s := by linarith
  by_contra hc
  push Not at hc
  have hlt : ∑ j ∈ Finset.range m, (s / m) < ∑ j ∈ Finset.range m, x (0 + j) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (by omega)⟩
      (fun j hj => by rw [zero_add]; exact hc j (Finset.mem_range.1 hj))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  have hm' : (m : ℝ) * (s / m) = s := by
    field_simp
  linarith

theorem l3_mbar_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (m : ℕ) (hm : 1 ≤ m) (z s : ℝ)
    (hsz : s < z) :
    Measure.infinitePi (fun _ : ℕ => μ) {x | l3Mk m z s x = 1} ≤
      (m : ℝ≥0∞) * μ (Set.Iic (s / m)) := by
  set ν := Measure.infinitePi (fun _ : ℕ => μ) with hν
  calc ν {x | l3Mk m z s x = 1}
      ≤ ν (⋃ j ∈ Finset.range m, {x : ℕ → ℝ | x j ≤ s / m}) := measure_mono (fun x hx => by
          obtain ⟨j, hj, hxj⟩ := l3_mark_small m hm z s hsz x hx
          simp only [Set.mem_iUnion]
          exact ⟨j, Finset.mem_range.2 hj, hxj⟩)
    _ ≤ ∑ j ∈ Finset.range m, ν {x : ℕ → ℝ | x j ≤ s / m} := measure_biUnion_finset_le _ _
    _ = ∑ j ∈ Finset.range m, μ (Set.Iic (s / m)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have := Measure.map_apply (μ := ν) (measurable_pi_apply j)
            (measurableSet_Iic (a := s / m))
          rw [hν, Measure.infinitePi_map_eval] at this
          rw [this]; rfl
    _ = (m : ℝ≥0∞) * μ (Set.Iic (s / m)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem l3_Iio_eq_Iic (μ : Measure ℝ) (hcont : ∀ a, μ {a} = 0) (y : ℝ) :
    μ (Set.Iio y) = μ (Set.Iic y) := by
  refine le_antisymm (measure_mono Set.Iio_subset_Iic_self) ?_
  calc μ (Set.Iic y) = μ (Set.Iio y ∪ {y}) := by rw [Set.Iio_union_right]
    _ ≤ μ (Set.Iio y) + μ {y} := measure_union_le _ _
    _ = μ (Set.Iio y) := by rw [hcont, add_zero]

theorem l3_cdf_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] (hcont : ∀ a, μ {a} = 0) :
    Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro a
  have hr : ContinuousWithinAt (cdf μ) (Set.Ici a) a := (cdf μ).right_continuous a
  have hl : ContinuousWithinAt (cdf μ) (Set.Iio a) a := by
    rw [(monotone_cdf μ).continuousWithinAt_Iio_iff_leftLim_eq]
    have h1 := (cdf μ).measure_singleton a
    rw [measure_cdf, hcont a] at h1
    have h2 : cdf μ a - Function.leftLim (cdf μ) a ≤ 0 := ENNReal.ofReal_eq_zero.1 h1.symm
    have h3 : Function.leftLim (cdf μ) a ≤ cdf μ a := (monotone_cdf μ).leftLim_le le_rfl
    linarith
  exact continuousAt_iff_continuous_left'_right'.2 ⟨hl, hr.mono Set.Ioi_subset_Ici_self⟩

/-- With a continuous law, positive mass below `b` can be split at some `c ≤ b` into two parts
of positive mass. -/
theorem l3_split_point (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hcont : ∀ a, μ {a} = 0) (b : ℝ) (hb : 0 < μ (Set.Iio b)) :
    ∃ c, c ≤ b ∧ 0 < μ (Set.Iio c) ∧ 0 < μ (Set.Ico c b) := by
  have hφ : ∀ y, (μ (Set.Iio y)).toReal = cdf μ y := fun y => by
    rw [cdf_eq_real, measureReal_def, l3_Iio_eq_Iic μ hcont y]
  have hb0 : 0 < b := by
    by_contra hc
    push Not at hc
    have := measure_mono (μ := μ) (Set.Iio_subset_Iio hc)
    rw [hμ] at this
    exact absurd (lt_of_lt_of_le hb this) (lt_irrefl 0)
  have hφ0 : cdf μ 0 = 0 := by rw [← hφ, hμ, ENNReal.toReal_zero]
  have hφb : 0 < cdf μ b := by
    rw [← hφ]; exact ENNReal.toReal_pos (ne_of_gt hb) (measure_ne_top _ _)
  have hivt := intermediate_value_Icc hb0.le (l3_cdf_cont μ hcont).continuousOn
  obtain ⟨c, ⟨hc0, hcb⟩, hcv⟩ := hivt (show cdf μ b / 2 ∈ Set.Icc (cdf μ 0) (cdf μ b) by
    rw [hφ0]; constructor <;> linarith)
  refine ⟨c, hcb, ?_, ?_⟩
  · have : 0 < (μ (Set.Iio c)).toReal := by rw [hφ, hcv]; linarith
    exact ENNReal.toReal_pos_iff.1 this |>.1
  · have hU : μ (Set.Iio b) = μ (Set.Iio c) + μ (Set.Ico c b) := by
      rw [← Set.Iio_union_Ico_eq_Iio hcb]
      exact measure_union ((Set.Iio_disjoint_Ici le_rfl).mono_right Set.Ico_subset_Ici_self)
        measurableSet_Ico
    have h1 : (μ (Set.Iio b)).toReal = (μ (Set.Iio c)).toReal + (μ (Set.Ico c b)).toReal := by
      rw [hU, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have h2 : 0 < (μ (Set.Ico c b)).toReal := by
      rw [hφ, hφ] at h1; rw [hcv] at h1; linarith
    exact ENNReal.toReal_pos_iff.1 h2 |>.1

/-- On the event `x₀ < c ≤ x_m`, small demands on the first `m + 1` dates, and a clearing
demand on date `m + 1`, the first date has positive expiry and no mark. -/
theorem l3_box_path (m : ℕ) (hm2 : 2 ≤ m) (z s b c : ℝ) (hsz : s < z) (hbm : (m : ℝ) * b ≤ s)
    (x : ℕ → ℝ) (h0 : 0 ≤ x 0 ∧ x 0 < c) (hmid : ∀ j, 1 ≤ j → j < m → 0 ≤ x j ∧ x j < b)
    (hlast : c ≤ x m ∧ x m < b) (hclear : z ≤ x (m + 1)) :
    0 < l3Rc m z s x ∧ l3Mk m z s x = 0 := by
  have hm : 1 ≤ m := by omega
  have hbpos : 0 < b := by linarith [h0.1, h0.2, hlast.1, hlast.2]
  have hmb : b ≤ (m : ℝ) * b := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hbz : b < z := by linarith
  have hxlt : ∀ i, i ≤ m → 0 ≤ x i ∧ x i < b := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; exact ⟨h0.1, by linarith [h0.2, hlast.1, hlast.2]⟩
    · rcases Nat.lt_or_ge i m with h' | h'
      · exact hmid i h h'
      · have : i = m := by omega
        subst this; exact ⟨by linarith [h0.1, h0.2, hlast.1], hlast.2⟩
  have hN : clearingLength x z 0 = m + 2 := by
    refine (l3_CL_eq_succ_iff x z 0 (m + 1)).2 ⟨by simpa using hclear, fun i hi => ?_⟩
    rw [zero_add]
    linarith [(hxlt i (by omega)).2]
  have hnn : ∀ i, i ≤ m + 1 → 0 ≤ x i := by
    intro i hi
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · exact (hxlt i (by omega)).1
    · have : i = m + 1 := by omega
      subst this; linarith
  have hZ1 : ∑ j ∈ Finset.range m, x (1 + j) < s := by
    have hlt : ∑ j ∈ Finset.range m, x (1 + j) < ∑ j ∈ Finset.range m, b :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (by omega)⟩
        (fun j hj => (hxlt (1 + j) (by have := Finset.mem_range.1 hj; omega)).2)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    linarith
  have hval : ∀ σ, s ≤ σ → σ < z → l3R m (m + 2) x 0 σ = x m - x 0 := by
    intro σ hσs hσz
    have hR3 : ∀ j, 3 ≤ j → l3R m (m + 2) x j σ = 0 :=
      fun j hj => l3_R_out m (m + 2) hm x j (by omega) σ
    have hR2 : l3R m (m + 2) x 2 σ = 0 := by
      rw [l3_R_in m (m + 2) hm x 2 (by omega) σ]
      have hs3 : ∑ j ∈ Finset.Ico (2 + 1) (2 + m), l3R m (m + 2) x j σ = 0 :=
        Finset.sum_eq_zero (fun j hj => hR3 j (by rw [Finset.mem_Ico] at hj; omega))
      have hZ2 : z ≤ ∑ j ∈ Finset.range m, x (2 + j) := by
        have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.2 (by omega)
        have := Finset.single_le_sum (fun j hj => hnn (2 + j)
          (by have := Finset.mem_range.1 hj; omega)) hmem
        rw [show 2 + (m - 1) = m + 1 by omega] at this
        linarith
      rw [hs3]
      exact max_eq_left (by linarith)
    have hR1 : l3R m (m + 2) x 1 σ = σ - ∑ j ∈ Finset.range m, x (1 + j) := by
      rw [l3_R_in m (m + 2) hm x 1 (by omega) σ]
      have hs2 : ∑ j ∈ Finset.Ico (1 + 1) (1 + m), l3R m (m + 2) x j σ = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        rw [Finset.mem_Ico] at hj
        rcases (show j = 2 ∨ 3 ≤ j by omega) with h | h
        · rw [h]; exact hR2
        · exact hR3 j h
      rw [hs2, sub_zero]
      exact max_eq_right (by linarith)
    rw [l3_R_in m (m + 2) hm x 0 (by omega) σ]
    have hs1 : ∑ j ∈ Finset.Ico (0 + 1) (0 + m), l3R m (m + 2) x j σ =
        σ - ∑ j ∈ Finset.range m, x (1 + j) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 + 1 < 0 + m)]
      have h0' : ∑ j ∈ Finset.Ico (0 + 1 + 1) (0 + m), l3R m (m + 2) x j σ = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        rw [Finset.mem_Ico] at hj
        rcases (show j = 2 ∨ 3 ≤ j by omega) with h | h
        · rw [h]; exact hR2
        · exact hR3 j h
      rw [h0', add_zero, zero_add]
      exact hR1
    have hZ : ∑ j ∈ Finset.range m, x (1 + j) - ∑ j ∈ Finset.range m, x (0 + j) = x m - x 0 := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [zero_add]
      have e : ∑ j ∈ Finset.range m', x (1 + j) = ∑ j ∈ Finset.range m', x (j + 1) :=
        Finset.sum_congr rfl (fun j _ => by rw [add_comm])
      rw [e, show 1 + m' = m' + 1 by omega]
      ring
    rw [hs1]
    have e2 : σ - ∑ j ∈ Finset.range m, x (0 + j) - (σ - ∑ j ∈ Finset.range m, x (1 + j)) =
        x m - x 0 := by linarith
    rw [e2]
    exact max_eq_right (by linarith [h0.2, hlast.1])
  constructor
  · unfold l3Rc
    rw [hN, l3_rfe_R0, hval s le_rfl hsz]
    linarith [h0.2, hlast.1]
  · unfold l3Mk reversedFirstMark
    rw [if_pos hsz, hN, l3_rfe_R0]
    apply l3_deriv_eq
    filter_upwards [Ico_mem_nhdsGE hsz] with σ hσ
    rw [hval σ hσ.1 hσ.2, hval s le_rfl hsz]
    ring

/-- A box of the first `n` draws has the product probability. -/
theorem l3_box_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (A : ℕ → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) (hpos : ∀ i < n, 0 < μ (A i)) :
    0 < Measure.infinitePi (fun _ : ℕ => μ) {x | ∀ i < n, x i ∈ A i} := by
  have hX : Measurable (fun ω i => S.D (0 + i) ω) :=
    measurable_pi_lambda _ (fun i => l3_D_meas S (0 + i))
  have hset : MeasurableSet {x : ℕ → ℝ | ∀ i < n, x i ∈ A i} := by
    have e : {x : ℕ → ℝ | ∀ i < n, x i ∈ A i} = ⋂ i ∈ Finset.range n, (fun x => x i) ⁻¹' A i := by
      ext x; simp
    rw [e]
    exact Finset.measurableSet_biInter _ (fun i _ => measurable_pi_apply i (hA i))
  rw [← l3_law_shift S 0, Measure.map_apply hX hset]
  have e2 : (fun ω i => S.D (0 + i) ω) ⁻¹' {x : ℕ → ℝ | ∀ i < n, x i ∈ A i} =
      {ω | ∀ i < n, S.D (0 + i) ω ∈ A i} := by
    ext ω; simp
  rw [e2, (l3_box S.P μ (fun k => S.𝓕 (0 + k)) (fun a b hab => S.𝓕.mono (by omega))
    (fun k => S.D (0 + k)) (fun k => (S.meas (0 + k)).mono (S.𝓕.mono (by omega)) le_rfl)
    (fun k => S.𝓕.le _) (fun k => S.indep (0 + k)) (fun k => S.law (0 + k)) A hA n).2]
  exact CanonicallyOrderedAdd.prod_pos.2 (fun i hi => hpos i (Finset.mem_range.1 hi))

theorem l3_alpha_pos2 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) : 0 < μ (Set.Ici (nvTarget μ h p)) := by
  have h1 := l3_Iio_le μ hμ h p hh hp
  have h2 : (μ (Set.Iio (nvTarget μ h p))).toReal + (μ (Set.Ici (nvTarget μ h p))).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measure_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici, Set.Iio_union_Ici,
      measure_univ, ENNReal.toReal_one]
  have h3 : p / (p + h) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h4 : 0 < (μ (Set.Ici (nvTarget μ h p))).toReal := by linarith
  exact (ENNReal.toReal_pos_iff.1 h4).1

/-- Part 2(a): with `m ≥ 2` and a continuous demand law, no target in `[0, z*)` satisfies both
conditions. -/
theorem l3_part2a {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (m : ℕ) (hm2 : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w)
    (S : DemandEnv μ) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ)))
    (hcont : ∀ a : ℝ, μ {a} = 0) (s : ℝ) (hs : s ∈ Set.Ico 0 (nvTarget μ h p)) :
    ¬ ((∃ d, HasDerivWithinAt W d (Set.Ici s) s ∧
          p - (p + h) * (μ (Set.Iic s)).toReal ≤ w * d) ∧
        w * (expiryFrequency S m s).toReal ≤ p - (p + h) * (μ (Set.Iio s)).toReal) := by
  rintro ⟨⟨d, hd, h1⟩, h2⟩
  set z := nvTarget μ h p with hzdef
  obtain ⟨hs0, hsz⟩ := hs
  have hm : 1 ≤ m := by omega
  set ν := Measure.infinitePi (fun _ : ℕ => μ) with hν
  have hFs : (μ (Set.Iic s)).toReal < p / (p + h) := by
    by_contra hc
    push Not at hc
    have : z ≤ s := csInf_le ⟨0, fun y hy => hy.1⟩ ⟨hs0, hc⟩
    linarith
  have hA : 0 < p - (p + h) * (μ (Set.Iic s)).toReal := by
    have h3 := mul_lt_mul_of_pos_left hFs (by linarith : (0 : ℝ) < p + h)
    have e : (p + h) * (p / (p + h)) = p := by field_simp
    linarith
  have hqr : (μ (Set.Iio z)).toReal < 1 := by
    have := l3_Iio_le μ hμ h p hh hp
    have h3 : p / (p + h) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hq : μ (Set.Iio z) < 1 := by
    have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).1
      (by rw [ENNReal.toReal_one]; exact hqr)
    exact this
  rw [l3_freq_eq hμ S m hm z s hq hs0 hsz.le, l3_Iio_eq_Iic μ hcont s] at h2
  have hdm := l3_d_le_mbar hμ m hm S W hW z hqr s hs0 hsz d hd
  rw [l3_int_Mk m hm z s] at hdm
  set mbar := (ν {x | l3Mk m z s x = 1}).toReal with hmbar
  set β := (ν {x | 0 < l3Rc m z s x}).toReal with hβ
  have hwpos : 0 < w := by
    rcases eq_or_lt_of_le hw with h0 | h0
    · rw [← h0, zero_mul] at h1; linarith
    · exact h0
  have hmbar0 : 0 < mbar := by
    have : 0 < w * d := by linarith
    have hd0 : 0 < d := pos_of_mul_pos_right this hw
    linarith
  have hsmall : 0 < μ (Set.Iio (s / m)) := by
    have h3 := l3_mbar_le (μ := μ) m hm z s hsz
    have h4 : 0 < ν {x | l3Mk m z s x = 1} := (ENNReal.toReal_pos_iff.1 hmbar0).1
    rw [l3_Iio_eq_Iic μ hcont]
    by_contra hc
    push Not at hc
    have h5 : μ (Set.Iic (s / m)) = 0 := le_antisymm hc zero_le
    rw [h5, mul_zero] at h3
    exact absurd (lt_of_lt_of_le h4 h3) (lt_irrefl 0)
  obtain ⟨c, hcb, hc1, hc2⟩ := l3_split_point μ hμ hcont (s / m) hsmall
  set b := s / m with hbdef
  have hbm : (m : ℝ) * b ≤ s := by
    have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    rw [hbdef, mul_div_cancel₀ s (ne_of_gt this)]
  set A : ℕ → Set ℝ := fun i => if i = 0 then Set.Ico 0 c else if i < m then Set.Ico 0 b
    else if i = m then Set.Ico c b else Set.Ici z with hAdef
  have hAm : ∀ i, MeasurableSet (A i) := fun i => by
    simp only [hAdef]
    split_ifs
    · exact measurableSet_Ico
    · exact measurableSet_Ico
    · exact measurableSet_Ico
    · exact measurableSet_Ici
  have hIco0 : ∀ y, μ (Set.Iio y) ≤ μ (Set.Ico 0 y) := by
    intro y
    calc μ (Set.Iio y) ≤ μ (Set.Iio 0 ∪ Set.Ico 0 y) := measure_mono (fun x hx => by
          rcases lt_or_ge x 0 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, hx⟩)
      _ ≤ μ (Set.Iio 0) + μ (Set.Ico 0 y) := measure_union_le _ _
      _ = μ (Set.Ico 0 y) := by rw [hμ, zero_add]
  have hApos : ∀ i < m + 2, 0 < μ (A i) := by
    intro i hi
    simp only [hAdef]
    split_ifs with h0 h1 h2
    · exact lt_of_lt_of_le hc1 (hIco0 c)
    · exact lt_of_lt_of_le hsmall (hIco0 b)
    · exact hc2
    · have := l3_alpha_pos2 μ hμ h p hh hp
      exact this
  have hboxpos := l3_box_pos S A hAm (m + 2) hApos
  have hMkm : MeasurableSet {x : ℕ → ℝ | l3Mk m z s x = 1} :=
    measurableSet_eq_fun (l3Mk_meas m hm z s) measurable_const
  have hboxsub : {x : ℕ → ℝ | ∀ i < m + 2, x i ∈ A i} ⊆
      {x | 0 < l3Rc m z s x} \ {x | l3Mk m z s x = 1} := by
    intro x hx
    have hx0 : x 0 ∈ Set.Ico 0 c := by
      have := hx 0 (by omega); simpa [hAdef] using this
    have hxm : x m ∈ Set.Ico c b := by
      have := hx m (by omega)
      simpa [hAdef, show m ≠ 0 by omega] using this
    have hxc : x (m + 1) ∈ Set.Ici z := by
      have := hx (m + 1) (by omega)
      simpa [hAdef] using this
    have hxj : ∀ j, 1 ≤ j → j < m → 0 ≤ x j ∧ x j < b := by
      intro j hj1 hj2
      have := hx j (by omega)
      simpa [hAdef, show j ≠ 0 by omega, hj2] using this
    have := l3_box_path m hm2 z s b c hsz hbm x hx0 hxj hxm hxc
    exact ⟨this.1, fun h => by simp only [Set.mem_ofPred_eq] at h; rw [this.2] at h; norm_num at h⟩
  have htie := l3_tie_null hcont S m hm2 z s hsz
  have hineq : ν {x | l3Mk m z s x = 1} + ν {x : ℕ → ℝ | ∀ i < m + 2, x i ∈ A i} ≤
      ν {x | 0 < l3Rc m z s x} := by
    have e1 : ν {x | l3Mk m z s x = 1} ≤
        ν ({x | 0 < l3Rc m z s x} ∩ {x | l3Mk m z s x = 1}) := by
      calc ν {x | l3Mk m z s x = 1}
          ≤ ν (({x | 0 < l3Rc m z s x} ∩ {x | l3Mk m z s x = 1}) ∪
              {x | l3Mk m z s x = 1 ∧ l3Rc m z s x ≤ 0}) := measure_mono (fun x hx => by
            by_cases hpos : 0 < l3Rc m z s x
            · exact Or.inl ⟨hpos, hx⟩
            · exact Or.inr ⟨hx, not_lt.1 hpos⟩)
        _ ≤ ν ({x | 0 < l3Rc m z s x} ∩ {x | l3Mk m z s x = 1}) +
              ν {x | l3Mk m z s x = 1 ∧ l3Rc m z s x ≤ 0} := measure_union_le _ _
        _ = ν ({x | 0 < l3Rc m z s x} ∩ {x | l3Mk m z s x = 1}) := by rw [htie, add_zero]
    calc ν {x | l3Mk m z s x = 1} + ν {x : ℕ → ℝ | ∀ i < m + 2, x i ∈ A i}
        ≤ ν ({x | 0 < l3Rc m z s x} ∩ {x | l3Mk m z s x = 1}) +
            ν ({x | 0 < l3Rc m z s x} \ {x | l3Mk m z s x = 1}) :=
          add_le_add e1 (measure_mono hboxsub)
      _ = ν {x | 0 < l3Rc m z s x} := measure_inter_add_sdiff _ hMkm
  have hlt : mbar < β := by
    have h3 := ENNReal.toReal_mono (measure_ne_top _ _) hineq
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h3
    have h4 : 0 < (ν {x : ℕ → ℝ | ∀ i < m + 2, x i ∈ A i}).toReal :=
      ENNReal.toReal_pos (ne_of_gt hboxpos) (measure_ne_top _ _)
    linarith
  have k1 := mul_lt_mul_of_pos_left hlt hwpos
  have k2 := mul_le_mul_of_nonneg_left hdm hw
  linarith



/-! ## Assembly -/

theorem l3_q_lt {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) (h p : ℝ)
    (hh : 0 < h) (hp : 0 < p) : μ (Set.Iio (nvTarget μ h p)) < 1 := by
  have h1 := l3_Iio_le μ hμ h p hh hp
  have h3 : p / (p + h) < 1 := by rw [div_lt_one (by linarith)]; linarith
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).1
    (by rw [ENNReal.toReal_one]; linarith)

/-- `b(0) = 0`. -/
theorem l3_freq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) (z : ℝ) (hq : μ (Set.Iio z) < 1) (hz : 0 ≤ z) :
    expiryFrequency S m 0 = 0 := by
  rw [l3_freq_eq hμ S m hm z 0 hq le_rfl hz]
  have hX : Measurable (fun ω i => S.D (0 + i) ω) :=
    measurable_pi_lambda _ (fun i => l3_D_meas S (0 + i))
  have hset : MeasurableSet {x : ℕ → ℝ | 0 < l3Rc m z 0 x} :=
    measurableSet_lt measurable_const (l3Rc_meas m hm z 0)
  rw [← l3_law_shift S 0, Measure.map_apply hX hset, measure_eq_zero_iff_ae_notMem]
  filter_upwards [l3_demand_nonneg hμ S] with ω hω
  intro hmem
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hmem
  have := l3_R_le m hm (clearingLength (fun i => S.D (0 + i) ω) z 0) (fun i => S.D (0 + i) ω)
    (fun k => hω _) 0 le_rfl
  unfold l3Rc at hmem
  linarith

/-- Part 1 of Lemma 3. -/
theorem l3_part1 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ)))
    (s : ℝ) (hs : s ∈ Set.Icc 0 (nvTarget μ h p))
    (hopt : avgCost S m h p w (fun _ _ => s) = optCost μ m h p w) :
    (∃ d, HasDerivWithinAt W d (Set.Ici s) s ∧ p - (p + h) * (μ (Set.Iic s)).toReal ≤ w * d) ∧
      w * (expiryFrequency S m s).toReal ≤ p - (p + h) * (μ (Set.Iio s)).toReal := by
  obtain ⟨hs0, hsz⟩ := hs
  have hshape := expiry_rate_shape μ hμ hint m hm S W hW
  refine ⟨?_, ?_⟩
  · obtain ⟨d, hd⟩ := l3_rderiv_exists W hshape.1 hshape.2.1 s hs0
    exact ⟨d, hd, l3_cond1 hμ hint m hm h p w hh hp hw S W hW s hs0 hopt d hd⟩
  · have hq := l3_q_lt hμ h p hh hp
    rcases eq_or_lt_of_le hs0 with h0 | hpos
    · rw [← h0, l3_freq_zero hμ S m hm _ hq (Real.sInf_nonneg (fun y hy => hy.1)), hμ,
        ENNReal.toReal_zero, mul_zero, mul_zero, sub_zero]
      exact hp.le
    · rw [l3_freq_eq hμ S m hm _ s hq hs0 hsz]
      exact l3_cond2_pos hμ hint m hm h p w hh hp hw S W hW s hpos hsz hopt

/-- Part 2(b): if some fixed target is optimal, then so is `z*`. -/
theorem l3_part2b {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm2 : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) (S : DemandEnv μ) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ)))
    (hcont : ∀ a : ℝ, μ {a} = 0)
    (hex : ∃ s : ℝ, avgCost S m h p w (fun _ _ => s) = optCost μ m h p w) :
    avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w := by
  have hm : 1 ≤ m := by omega
  set z := nvTarget μ h p with hzdef
  obtain ⟨s, hs⟩ := hex
  have hbelow : ∀ s', s' ∈ Set.Ico 0 z →
      avgCost S m h p w (fun _ _ => s') = optCost μ m h p w → False := by
    intro s' hs' hopt
    exact l3_part2a hμ m hm2 h p w hh hp hw S W hW hcont s' hs'
      (l3_part1 hμ hint m hm h p w hh hp hw S W hW s' ⟨hs'.1, hs'.2.le⟩ hopt)
  rcases lt_or_ge s 0 with hneg | hnn
  · exfalso
    refine hbelow 0 ⟨le_rfl, hz⟩ ?_
    rw [← hs]
    exact (l3_avg_neg S m h p w s hneg.le).symm
  · rcases lt_or_ge s z with hlt | hge
    · exact absurd hs (fun h' => hbelow s ⟨hnn, hlt⟩ h')
    · refine le_antisymm ?_ (l3_opt_le_const S m h p w z)
      rw [← hs, l3_avg_const hμ hint m hm h p w hh hp hw S S W hW z hz.le,
        l3_avg_const hμ hint m hm h p w hh hp hw S S W hW s hnn]
      apply ENNReal.ofReal_le_ofReal
      have hg := l3_mis_above μ hint h p hh hp s hge
      have hWm := (expiry_rate_shape μ hμ hint m hm S W hW).1 (Set.mem_Ici.2 hz.le)
        (Set.mem_Ici.2 hnn) hge
      have := mul_le_mul_of_nonneg_left hWm hw
      linarith

/-- Part 2(c). -/
theorem l3_part2c {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm2 : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 < w) (hz : 0 < nvTarget μ h p) (S : DemandEnv μ) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ)))
    (hcont : ∀ a : ℝ, μ {a} = 0) :
    (∃ s : ℝ, avgCost S m h p w (fun _ _ => s) = optCost μ m h p w) ↔
      expiryFrequency S m (nvTarget μ h p) = 0 := by
  have hm : 1 ≤ m := by omega
  set z := nvTarget μ h p with hzdef
  have hF : (μ (Set.Iio z)).toReal = p / (p + h) := by
    refine le_antisymm (l3_Iio_le μ hμ h p hh hp) ?_
    rw [l3_Iio_eq_Iic μ hcont]
    exact l3_cdf_ge μ h p hh hp
  have e0 : p - (p + h) * (μ (Set.Iio z)).toReal = 0 := by
    rw [hF]; field_simp; ring
  have hq := l3_q_lt hμ h p hh hp
  have hbfin : expiryFrequency S m z ≠ ⊤ := by
    rw [l3_freq_eq hμ S m hm z z hq hz.le le_rfl]; exact measure_ne_top _ _
  constructor
  · intro hex
    have hopt := l3_part2b hμ hint m hm2 h p w hh hp hw.le hz S W hW hcont hex
    have h2 := (l3_part1 hμ hint m hm h p w hh hp hw.le S W hW z ⟨hz.le, le_rfl⟩ hopt).2
    rw [e0] at h2
    have h3 : (expiryFrequency S m z).toReal = 0 := by
      have h4 : (expiryFrequency S m z).toReal ≤ 0 := by
        by_contra hc
        push Not at hc
        have := mul_pos hw hc
        linarith
      exact le_antisymm h4 ENNReal.toReal_nonneg
    rcases (ENNReal.toReal_eq_zero_iff _).1 h3 with h5 | h5
    · exact h5
    · exact absurd h5 hbfin
  · intro hb
    refine ⟨z, ?_⟩
    refine ((newsvendor_target_optimal_iff μ hμ hint m hm h p w hh hp hw.le hz S).1).2 ?_
    rw [hb, ENNReal.toReal_zero, mul_zero, e0]

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) (S : DemandEnv μ) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ))) :
    (∀ s ∈ Set.Icc 0 (nvTarget μ h p), avgCost S m h p w (fun _ _ => s) = optCost μ m h p w →
      (∃ d, HasDerivWithinAt W d (Set.Ici s) s ∧ p - (p + h) * (μ (Set.Iic s)).toReal ≤ w * d) ∧
      w * (expiryFrequency S m s).toReal ≤ p - (p + h) * (μ (Set.Iio s)).toReal) ∧
    (2 ≤ m → (∀ a : ℝ, μ {a} = 0) →
      (∀ s ∈ Set.Ico 0 (nvTarget μ h p), ¬ ((∃ d, HasDerivWithinAt W d (Set.Ici s) s ∧
          p - (p + h) * (μ (Set.Iic s)).toReal ≤ w * d) ∧
          w * (expiryFrequency S m s).toReal ≤ p - (p + h) * (μ (Set.Iio s)).toReal)) ∧
      ((∃ s : ℝ, avgCost S m h p w (fun _ _ => s) = optCost μ m h p w) →
        avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w) ∧
      (0 < w → ((∃ s : ℝ, avgCost S m h p w (fun _ _ => s) = optCost μ m h p w) ↔
        expiryFrequency S m (nvTarget μ h p) = 0))) := by
  refine ⟨fun s hs hopt => l3_part1 hμ hint m hm h p w hh hp hw S W hW s hs hopt,
    fun hm2 hcont => ⟨fun s hs => l3_part2a hμ m hm2 h p w hh hp hw S W hW hcont s hs,
      fun hex => l3_part2b hμ hint m hm2 h p w hh hp hw hz S W hW hcont hex,
      fun hwpos => l3_part2c hμ hint m hm2 h p w hh hp hwpos hz S W hW hcont⟩⟩
