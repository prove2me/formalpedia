-- Prove2me | solution 1 for OnlineSteinitz.Reduction.tree_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:41:22.700143+00:00
-- url     : https://prove2.me/submissions/8b5785de-587e-4ad5-bcab-9f4d289a8e5f

import Definitions.hex_5c.hex_a3.Def_OnlineSteinitz_Reduction_Analysis

open scoped BigOperators

namespace OnlineSteinitz.Reduction.TreeAux
open OnlineSteinitz.Reduction

lemma ls_add_rs (m : ℕ) : leftSize m + rightSize m = m := by
  unfold leftSize rightSize; omega

lemma raw_succ (f a m : ℕ) (hm : ¬ m ≤ 1) :
    internalRaw (f + 1) a m = {(a, m)} ∪ internalRaw f a (leftSize m) ∪
      internalRaw f (a + leftSize m) (rightSize m) := by
  rw [internalRaw, if_neg hm]

lemma raw_bounds : ∀ (fuel a m : ℕ), ∀ u ∈ internalRaw fuel a m,
    a ≤ u.1 ∧ u.1 + u.2 ≤ a + m ∧ u.2 ≤ m ∧ 2 ≤ u.2 := by
  intro fuel
  induction fuel with
  | zero => intro a m u hu; simp [internalRaw] at hu
  | succ f ih =>
    intro a m u hu
    by_cases hm : m ≤ 1
    · simp [internalRaw, hm] at hu
    rw [raw_succ f a m hm] at hu
    simp only [Finset.mem_union, Finset.mem_singleton] at hu
    have h1 := ls_add_rs m
    have h2 : leftSize m < m := by unfold leftSize; omega
    have h3 : rightSize m < m := by unfold rightSize; omega
    rcases hu with (rfl | hu) | hu
    · simp; omega
    · obtain ⟨b1, b2, b3, b4⟩ := ih _ _ u hu; omega
    · obtain ⟨b1, b2, b3, b4⟩ := ih _ _ u hu; omega

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

noncomputable def locRes (w : ℕ → E) (a m k : ℕ) : E :=
  (∑ j ∈ Finset.range (k - a), w (a + j)) - (((k - a : ℕ) : ℝ) / m) • intervalTotal w a m

noncomputable def alphaR (b m k : ℕ) : ℝ :=
  min ((min m (k - b) : ℕ) / (leftSize m : ℝ)) (((b + m - max k b : ℕ) : ℝ) / (rightSize m : ℝ))

noncomputable def errR (w : ℕ → E) (b m : ℕ) : E :=
  intervalTotal w b (leftSize m) - ((leftSize m : ℝ) / m) • intervalTotal w b m

lemma locRes_small (w : ℕ → E) (a m k : ℕ) (hm : m ≤ 1) (h1 : a ≤ k) (h2 : k ≤ a + m) :
    locRes w a m k = 0 := by
  unfold locRes intervalTotal
  interval_cases m
  · have : k = a := by omega
    subst this; simp
  · rcases (show k = a ∨ k = a + 1 by omega) with rfl | rfl
    · simp
    · simp

lemma locRes_left_end (w : ℕ → E) (a m : ℕ) : locRes w a m a = 0 := by
  simp [locRes]

lemma locRes_right_end (w : ℕ → E) (a m : ℕ) (hm : m ≠ 0) : locRes w a m (a + m) = 0 := by
  unfold locRes intervalTotal
  have : a + m - a = m := by omega
  rw [this]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [div_self hm', one_smul, sub_self]

lemma vec_left (S A B : E) (c c' r : ℝ) (h : c = c' * r) :
    S - c • B = c' • (A - r • B) + (S - c' • A) := by
  rw [h, smul_sub, smul_smul]; abel

lemma vec_right (A B S : E) (c c'' d r : ℝ) (h1 : 1 - c = d - d * r) (h2 : c = c'' + d * r) :
    A + S - c • (A + B) = d • (A - r • (A + B)) + (S - c'' • B) := by
  have h3 : c'' = 1 - d := by linarith
  subst h2; subst h3
  module

lemma step_left (w : ℕ → E) (a m k : ℕ) (hm : 2 ≤ m) (hak : a < k) (hk : k ≤ a + leftSize m) :
    locRes w a m k = alphaR a m k • errR w a m + locRes w a (leftSize m) k := by
  have hs := ls_add_rs m
  have hL : 1 ≤ leftSize m := by unfold leftSize; omega
  have hR : 1 ≤ rightSize m := by unfold rightSize; omega
  have hLr : (leftSize m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hRr : (0:ℝ) < rightSize m := by exact_mod_cast (show 0 < rightSize m by omega)
  have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have halpha : alphaR a m k = ((k - a : ℕ) : ℝ) / leftSize m := by
    unfold alphaR
    rw [show min m (k - a) = k - a by omega, show max k a = k by omega]
    apply min_eq_left
    have h1 : ((k - a : ℕ) : ℝ) / leftSize m ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : k - a ≤ leftSize m)
    have h2 : 1 ≤ ((a + m - k : ℕ) : ℝ) / rightSize m := by
      rw [le_div_iff₀ hRr, one_mul]; exact_mod_cast (by omega : rightSize m ≤ a + m - k)
    linarith
  rw [halpha]
  unfold locRes errR
  apply vec_left
  field_simp

lemma step_right (w : ℕ → E) (a m k : ℕ) (hm : 2 ≤ m) (hk1 : a + leftSize m ≤ k) (hk2 : k < a + m) :
    locRes w a m k = alphaR a m k • errR w a m + locRes w (a + leftSize m) (rightSize m) k := by
  have hs := ls_add_rs m
  have hL : 1 ≤ leftSize m := by unfold leftSize; omega
  have hR : 1 ≤ rightSize m := by unfold rightSize; omega
  have hLr : (0:ℝ) < leftSize m := by exact_mod_cast (show 0 < leftSize m by omega)
  have hRr : (0:ℝ) < rightSize m := by exact_mod_cast (show 0 < rightSize m by omega)
  have hmr : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have halpha : alphaR a m k = ((a + m - k : ℕ) : ℝ) / rightSize m := by
    unfold alphaR
    rw [show min m (k - a) = k - a by omega, show max k a = k by omega]
    apply min_eq_right
    have h1 : 1 ≤ ((k - a : ℕ) : ℝ) / leftSize m := by
      rw [le_div_iff₀ hLr, one_mul]; exact_mod_cast (by omega : leftSize m ≤ k - a)
    have h2 : ((a + m - k : ℕ) : ℝ) / rightSize m ≤ 1 := by
      rw [div_le_one hRr]; exact_mod_cast (by omega : a + m - k ≤ rightSize m)
    linarith
  rw [halpha]
  unfold locRes errR intervalTotal
  have e1 : k - a = leftSize m + (k - (a + leftSize m)) := by omega
  have e2 : m = leftSize m + rightSize m := hs.symm
  have s1 : ∑ j ∈ Finset.range (k - a), w (a + j) = ∑ j ∈ Finset.range (leftSize m), w (a + j) +
      ∑ j ∈ Finset.range (k - (a + leftSize m)), w (a + leftSize m + j) := by
    rw [e1, Finset.sum_range_add]; simp only [add_assoc]
  have s2 : ∑ j ∈ Finset.range m, w (a + j) = ∑ j ∈ Finset.range (leftSize m), w (a + j) +
      ∑ j ∈ Finset.range (rightSize m), w (a + leftSize m + j) := by
    conv_lhs => rw [e2]
    rw [Finset.sum_range_add]; simp only [add_assoc]
  rw [s1, s2]
  have cm : ((k - a : ℕ) : ℝ) = (k : ℝ) - a := by rw [Nat.cast_sub (by omega)]
  have cR : ((k - (a + leftSize m) : ℕ) : ℝ) = (k : ℝ) - a - leftSize m := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have cd : ((a + m - k : ℕ) : ℝ) = (a : ℝ) + m - k := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hsr : (m : ℝ) = leftSize m + rightSize m := by exact_mod_cast e2
  apply vec_right
  · rw [cm, cd]; field_simp; rw [hsr]; ring
  · rw [cm, cR, cd]; field_simp; rw [hsr]; ring

theorem key (w : ℕ → E) : ∀ (fuel a m k : ℕ), m ≤ fuel + 1 → a ≤ k → k ≤ a + m →
    locRes w a m k = ∑ u ∈ (internalRaw fuel a m).filter (fun u => u.1 < k ∧ k < u.1 + u.2),
      alphaR u.1 u.2 k • errR w u.1 u.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro a m k hm h1 h2
    simp only [internalRaw, Finset.filter_empty, Finset.sum_empty]
    exact locRes_small w a m k (by omega) h1 h2
  | succ f ih =>
    intro a m k hm h1 h2
    by_cases hm1 : m ≤ 1
    · simp only [internalRaw, if_pos hm1, Finset.filter_empty, Finset.sum_empty]
      exact locRes_small w a m k hm1 h1 h2
    have hs := ls_add_rs m
    have hLm : leftSize m < m := by unfold leftSize; omega
    have hRL : rightSize m ≤ leftSize m := by unfold leftSize rightSize; omega
    -- endpoint cases
    by_cases hka : k = a
    · subst hka
      rw [locRes_left_end, eq_comm]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨b1, -, -, -⟩ := raw_bounds _ _ _ u hu.1
      omega
    by_cases hkb : k = a + m
    · subst hkb
      rw [locRes_right_end w a m (by omega), eq_comm]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨-, b2, -, -⟩ := raw_bounds _ _ _ u hu.1
      omega
    rw [raw_succ f a m hm1, Finset.filter_union, Finset.filter_union, Finset.filter_singleton,
      if_pos ⟨by omega, by omega⟩]
    by_cases hkL : k ≤ a + leftSize m
    · have hRe : (internalRaw f (a + leftSize m) (rightSize m)).filter
          (fun u => u.1 < k ∧ k < u.1 + u.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u hu
        obtain ⟨b1, -, -, -⟩ := raw_bounds _ _ _ u hu
        omega
      rw [hRe, Finset.union_empty, Finset.sum_union, Finset.sum_singleton,
        ← ih a (leftSize m) k (by omega) h1 hkL]
      · exact step_left w a m k (by omega) (by omega) hkL
      · rw [Finset.disjoint_singleton_left, Finset.mem_filter]
        intro hu
        obtain ⟨-, -, b3, -⟩ := raw_bounds _ _ _ _ hu.1
        simp at b3; omega
    · have hLe : (internalRaw f a (leftSize m)).filter
          (fun u => u.1 < k ∧ k < u.1 + u.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u hu
        obtain ⟨-, b2, -, -⟩ := raw_bounds _ _ _ u hu
        omega
      rw [hLe, Finset.union_empty, Finset.sum_union, Finset.sum_singleton,
        ← ih (a + leftSize m) (rightSize m) k (by omega) (by omega) (by omega)]
      · exact step_right w a m k (by omega) (by omega) (by omega)
      · rw [Finset.disjoint_singleton_left, Finset.mem_filter]
        intro hu
        obtain ⟨-, -, b3, -⟩ := raw_bounds _ _ _ _ hu.1
        simp at b3; omega

lemma nodeKey_val {T a m : ℕ} (ha : a ≤ T) (hm : m ≤ T) :
    (nodeKey T a m).1.val = a ∧ (nodeKey T a m).2.val = m := by
  simp [nodeKey, Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hm)]

lemma raw_le_T {T : ℕ} : ∀ u ∈ internalRaw T 0 T, u.1 ≤ T ∧ u.2 ≤ T ∧ 2 ≤ u.2 ∧ u.1 + u.2 ≤ T := by
  intro u hu
  obtain ⟨b1, b2, b3, b4⟩ := raw_bounds _ _ _ u hu
  omega

end OnlineSteinitz.Reduction.TreeAux

namespace OnlineSteinitz.Reduction
open TreeAux

theorem boundary_path_identity_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℕ) (hT : 0 < T) (w : ℕ → E) (k : ℕ) (hk : k ≤ T) :
    residual T w k = ∑ u ∈ boundaryPath T k, alpha u k • splitError w u := by
  have h0 : residual T w k = locRes w 0 T k := by
    simp [residual, locRes, intervalTotal]
  rw [h0, key w T 0 T k (by omega) (by omega) (by omega)]
  unfold boundaryPath internalNodes
  rw [Finset.filter_image, Finset.sum_image]
  · apply Finset.sum_congr
    · apply Finset.filter_congr
      intro u hu
      obtain ⟨h1, h2, -, -⟩ := raw_le_T u hu
      obtain ⟨e1, e2⟩ := nodeKey_val (T := T) h1 h2
      simp only [e1, e2]
    · intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨h1, h2, -, -⟩ := raw_le_T u hu.1
      obtain ⟨e1, e2⟩ := nodeKey_val (T := T) h1 h2
      simp only [alpha, splitError, alphaR, errR, e1, e2]
  · intro u hu v hv huv
    rw [Finset.coe_filter] at hu hv
    obtain ⟨u1, u2, -, -⟩ := raw_le_T u hu.1
    obtain ⟨v1, v2, -, -⟩ := raw_le_T v hv.1
    obtain ⟨e1, e2⟩ := nodeKey_val (T := T) u1 u2
    obtain ⟨f1, f2⟩ := nodeKey_val (T := T) v1 v2
    have := congrArg (fun x : Node T => (x.1.val, x.2.val)) huv
    simp only [e1, e2, f1, f2] at this
    exact Prod.ext (congrArg Prod.fst this) (congrArg Prod.snd this)

end OnlineSteinitz.Reduction

namespace OnlineSteinitz.Reduction.TreeAux
open OnlineSteinitz.Reduction

lemma raw_card : ∀ (fuel a m k : ℕ),
    ((internalRaw fuel a m).filter (fun u => u.1 < k ∧ k < u.1 + u.2)).card ≤ Nat.clog 2 m := by
  intro fuel
  induction fuel with
  | zero => intro a m k; simp [internalRaw]
  | succ f ih =>
    intro a m k
    by_cases hm1 : m ≤ 1
    · simp [internalRaw, hm1]
    have hs := ls_add_rs m
    have hRL : rightSize m ≤ leftSize m := by unfold leftSize rightSize; omega
    have hclog : Nat.clog 2 m = Nat.clog 2 (leftSize m) + 1 := by
      rw [Nat.clog_of_two_le (by norm_num) (by omega)]; rfl
    have hmono : Nat.clog 2 (rightSize m) ≤ Nat.clog 2 (leftSize m) := Nat.clog_mono_right 2 hRL
    rw [raw_succ f a m hm1, Finset.filter_union, Finset.filter_union]
    have hsing : (({(a, m)} : Finset (ℕ × ℕ)).filter (fun u => u.1 < k ∧ k < u.1 + u.2)).card ≤ 1 := by
      apply le_trans (Finset.card_filter_le _ _); simp
    by_cases hkL : k ≤ a + leftSize m
    · have hRe : (internalRaw f (a + leftSize m) (rightSize m)).filter
          (fun u => u.1 < k ∧ k < u.1 + u.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u hu
        obtain ⟨b1, -, -, -⟩ := raw_bounds _ _ _ u hu
        omega
      rw [hRe, Finset.union_empty]
      calc _ ≤ _ := Finset.card_union_le _ _
        _ ≤ 1 + Nat.clog 2 (leftSize m) := Nat.add_le_add hsing (ih _ _ _)
        _ = Nat.clog 2 m := by omega
    · have hLe : (internalRaw f a (leftSize m)).filter
          (fun u => u.1 < k ∧ k < u.1 + u.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u hu
        obtain ⟨-, b2, -, -⟩ := raw_bounds _ _ _ u hu
        omega
      rw [hLe, Finset.union_empty]
      calc _ ≤ _ := Finset.card_union_le _ _
        _ ≤ 1 + Nat.clog 2 (rightSize m) := Nat.add_le_add hsing (ih _ _ _)
        _ ≤ Nat.clog 2 m := by omega

end OnlineSteinitz.Reduction.TreeAux

namespace OnlineSteinitz.Reduction
open TreeAux

theorem tree_facts_aux (T : ℕ) :
    (∀ u ∈ internalNodes T, 2 ≤ u.2.val ∧ u.1.val + u.2.val ≤ T) ∧
      (∀ k : ℕ, (boundaryPath T k).card ≤ height T) ∧
      (∀ k : ℕ, ∀ u ∈ boundaryPath T k, 0 ≤ alpha u k ∧ alpha u k ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    unfold internalNodes at hu
    rw [Finset.mem_image] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    obtain ⟨h1, h2, h3, h4⟩ := raw_le_T v hv
    obtain ⟨e1, e2⟩ := nodeKey_val (T := T) h1 h2
    rw [e1, e2]; exact ⟨h3, h4⟩
  · intro k
    unfold boundaryPath internalNodes height
    rw [Finset.filter_image]
    calc _ ≤ _ := Finset.card_image_le
      _ ≤ _ := by
        apply le_trans _ (raw_card T 0 T k)
        apply Finset.card_le_card
        intro u hu
        rw [Finset.mem_filter] at hu ⊢
        obtain ⟨h1, h2, -, -⟩ := raw_le_T u hu.1
        obtain ⟨e1, e2⟩ := nodeKey_val (T := T) h1 h2
        rw [e1, e2] at hu
        exact hu
  · intro k u hu
    unfold boundaryPath internalNodes at hu
    rw [Finset.mem_filter, Finset.mem_image] at hu
    obtain ⟨⟨v, hv, rfl⟩, hk⟩ := hu
    obtain ⟨h1, h2, h3, h4⟩ := raw_le_T v hv
    obtain ⟨e1, e2⟩ := nodeKey_val (T := T) h1 h2
    rw [e1, e2] at hk
    unfold alpha
    rw [e1, e2]
    have hs := ls_add_rs v.2
    have hL : 0 < leftSize v.2 := by unfold leftSize; omega
    have hR : 0 < rightSize v.2 := by unfold rightSize; omega
    have hLr : (0:ℝ) < leftSize v.2 := by exact_mod_cast hL
    have hRr : (0:ℝ) < rightSize v.2 := by exact_mod_cast hR
    refine ⟨le_min (by positivity) (by positivity), ?_⟩
    by_cases hc : k - v.1 ≤ leftSize v.2
    · apply le_trans (min_le_left _ _)
      rw [div_le_one hLr]
      exact_mod_cast (by omega : min v.2 (k - v.1) ≤ leftSize v.2)
    · apply le_trans (min_le_right _ _)
      rw [div_le_one hRr]
      exact_mod_cast (by omega : v.1 + v.2 - max k v.1 ≤ rightSize v.2)

end OnlineSteinitz.Reduction

theorem solution (T : ℕ) :
    (∀ u ∈ OnlineSteinitz.Reduction.internalNodes T, 2 ≤ u.2.val ∧ u.1.val + u.2.val ≤ T) ∧
      (∀ k : ℕ, (OnlineSteinitz.Reduction.boundaryPath T k).card ≤ OnlineSteinitz.Reduction.height T) ∧
      (∀ k : ℕ, ∀ u ∈ OnlineSteinitz.Reduction.boundaryPath T k,
        0 ≤ OnlineSteinitz.Reduction.alpha u k ∧ OnlineSteinitz.Reduction.alpha u k ≤ 1) :=
  OnlineSteinitz.Reduction.tree_facts_aux T
