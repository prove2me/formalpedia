-- Prove2me | solution 1 for PLCMarkets.Rationality.PLConcave.eval_sub_le_of_supergrad
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:07:31.174261+00:00
-- url     : https://prove2.me/submissions/c6915d33-d1f2-49a2-b63a-807bbc675b4d

import Mathlib
import Definitions.hex_a0.hex_43.Def_PLCMarkets_Rationality_PLPieces

namespace PLCMarkets.Rationality.PLAux
open PLCMarkets.Rationality
open Filter Topology

def lbrk (L : List (ℚ × ℚ)) (k : ℕ) : ℚ := ((L.take k).map Prod.snd).sum

lemma lbrk_zero (L : List (ℚ × ℚ)) : lbrk L 0 = 0 := by simp [lbrk]

lemma lbrk_cons_succ (c a : ℚ) (L : List (ℚ × ℚ)) (k : ℕ) :
    lbrk ((c, a) :: L) (k + 1) = a + lbrk L k := by simp [lbrk]

lemma plEval_closed (L : List (ℚ × ℚ)) (x : ℝ) :
    plEval L x = ∑ k : Fin L.length,
      ((L.get k).1 : ℝ) * min (max (x - (lbrk L k : ℝ)) 0) ((L.get k).2 : ℝ) := by
  induction L generalizing x with
  | nil => simp [plEval]
  | cons s rest ih =>
    obtain ⟨c, a⟩ := s
    rw [plEval, ih]
    erw [Fin.sum_univ_succ]
    simp [lbrk_zero, lbrk_cons_succ, sub_sub]

lemma clamp_id (y a : ℝ) (ha : 0 ≤ a) : min (max y 0) a + max (y - a) 0 = max y 0 := by
  simp only [max_def, min_def]; split_ifs <;> linarith

lemma clamp_sum (L : List (ℚ × ℚ)) (hL : ∀ s ∈ L, 0 ≤ s.2) (y : ℝ) :
    ∑ k : Fin L.length, min (max (y - (lbrk L k : ℝ)) 0) ((L.get k).2 : ℝ)
      + max (y - (lbrk L L.length : ℝ)) 0 = max y 0 := by
  induction L generalizing y with
  | nil => simp [lbrk]
  | cons s rest ih =>
    obtain ⟨c, a⟩ := s
    have ha : (0 : ℝ) ≤ a := by exact_mod_cast hL (c, a) (by simp)
    have ih' := ih (fun s hs => hL s (by simp [hs])) (y - a)
    erw [Fin.sum_univ_succ]
    simp only [List.length_cons, List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, lbrk_cons_succ, lbrk_zero, Rat.cast_zero,
      sub_zero, Rat.cast_add, sub_sub] at ih' ⊢
    linarith [ih', clamp_id y a ha]

lemma eval_closed (f : PLConcave) (x : ℝ) :
    f.eval x = ∑ k : Fin f.segs.length,
      ((f.segs.get k).1 : ℝ) * min (max (x - (f.brk k : ℝ)) 0) ((f.segs.get k).2 : ℝ)
      + (f.tail : ℝ) * max (x - (f.brk f.segs.length : ℝ)) 0 := by
  rw [PLConcave.eval, plEval_closed]
  simp [PLConcave.brk, lbrk, List.take_length]

lemma clamp_sum_f (f : PLConcave) (y : ℝ) :
    ∑ k : Fin f.segs.length, min (max (y - (f.brk k : ℝ)) 0) ((f.segs.get k).2 : ℝ)
      + max (y - (f.brk f.segs.length : ℝ)) 0 = max y 0 :=
  clamp_sum f.segs (fun s hs => le_of_lt (f.amount_pos s hs)) y

lemma brk_succ_le (f : PLConcave) (n : ℕ) : f.brk n ≤ f.brk (n + 1) := by
  unfold PLConcave.brk
  rw [List.take_add_one]
  simp only [List.map_append, List.sum_append, le_add_iff_nonneg_right]
  cases h : f.segs[n]? with
  | none => simp
  | some s =>
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    exact le_of_lt (f.amount_pos s (List.mem_iff_getElem?.2 ⟨n, h⟩))

lemma brk_mono (f : PLConcave) : Monotone f.brk := monotone_nat_of_le_succ (brk_succ_le f)

lemma brk_nonneg (f : PLConcave) (k : ℕ) : 0 ≤ f.brk k := by
  have := brk_mono f (Nat.zero_le k)
  simpa [PLConcave.brk] using this

lemma brk_succ_fin (f : PLConcave) (k : Fin f.segs.length) :
    f.brk ((k : ℕ) + 1) = f.brk k + (f.segs.get k).2 := by
  unfold PLConcave.brk
  rw [List.take_add_one]
  simp [List.getElem?_eq_getElem k.2]

lemma lt_of_brk_lt (f : PLConcave) {i j : ℕ} (h : (f.brk i : ℝ) < f.brk j) : i < j := by
  by_contra hc
  have := brk_mono f (not_lt.1 hc)
  have h' : f.brk i < f.brk j := by exact_mod_cast h
  linarith

lemma slope_anti (f : PLConcave) {k k' : Fin f.segs.length} (h : k ≤ k') :
    (f.segs.get k').1 ≤ (f.segs.get k).1 := by
  rcases h.lt_or_eq with h | h
  · exact List.pairwise_iff_get.1 f.slope_antitone k k' h
  · rw [h]

lemma tail_le_get (f : PLConcave) (k : Fin f.segs.length) : f.tail ≤ (f.segs.get k).1 :=
  f.tail_le _ (List.get_mem _ _)

lemma brk_fin_succ_le_len (f : PLConcave) (k : Fin f.segs.length) :
    f.brk ((k : ℕ) + 1) ≤ f.brk f.segs.length := brk_mono f (by omega)

/-! real clamp helpers -/

lemma phi_lt_a {x B a : ℝ} (h : min (max (x - B) 0) a < a) : x < B + a := by
  by_contra hc
  have : a ≤ max (x - B) 0 := le_max_of_le_left (by linarith)
  rw [min_eq_right this] at h
  exact lt_irrefl _ h

lemma phi_pos {x B a : ℝ} (h : 0 < min (max (x - B) 0) a) : B < x := by
  by_contra hc
  have : max (x - B) 0 = 0 := max_eq_right (by linarith)
  rw [this] at h
  have := min_le_left (0 : ℝ) a
  linarith

lemma phi_nonneg {x B a : ℝ} (ha : 0 ≤ a) : 0 ≤ min (max (x - B) 0) a :=
  le_min (le_max_right _ _) ha

lemma phi_mono {x y B a : ℝ} (hxy : x ≤ y) :
    min (max (x - B) 0) a ≤ min (max (y - B) 0) a :=
  min_le_min_right _ (max_le_max_right 0 (by linarith))

lemma phi_zero_of_le {x B a : ℝ} (h : x ≤ B) (ha : 0 ≤ a) : min (max (x - B) 0) a = 0 := by
  rw [max_eq_right (by linarith), min_eq_left ha]

lemma psi_pos {x B : ℝ} (h : 0 < max (x - B) 0) : B < x := by
  by_contra hc
  rw [max_eq_right (by linarith)] at h
  exact lt_irrefl _ h

lemma mul_le_of_pos_imp {s c Δ : ℝ} (hΔ : 0 ≤ Δ) (h : 0 < Δ → s ≤ c) : s * Δ ≤ c * Δ := by
  rcases hΔ.lt_or_eq with h' | h'
  · exact mul_le_mul_of_nonneg_right (h h') hΔ
  · rw [← h']; simp

lemma amount_pos_get (f : PLConcave) (k : Fin f.segs.length) : (0 : ℝ) < (f.segs.get k).2 := by
  exact_mod_cast f.amount_pos _ (List.get_mem _ _)

/-! The four results -/

theorem supergrad (f : PLConcave) (x μ : ℝ) (hx : 0 ≤ x)
    (hup : ∀ σ, f.IsUp x σ → (f.pslope σ : ℝ) ≤ μ)
    (hdown : ∀ σ, f.IsDown x σ → μ ≤ (f.pslope σ : ℝ))
    (y : ℝ) (hy : 0 ≤ y) :
    f.eval y - f.eval x ≤ μ * (y - x) := by
  rw [eval_closed, eval_closed]
  have hidy := clamp_sum_f f y
  have hidx := clamp_sum_f f x
  rw [max_eq_left hy] at hidy
  rw [max_eq_left hx] at hidx
  set B : ℕ → ℝ := fun k => (f.brk k : ℝ) with hB
  set a : Fin f.segs.length → ℝ := fun k => ((f.segs.get k).2 : ℝ) with ha
  set c : Fin f.segs.length → ℝ := fun k => ((f.segs.get k).1 : ℝ) with hc
  have key : ∀ k : Fin f.segs.length,
      c k * min (max (y - B k) 0) (a k) - c k * min (max (x - B k) 0) (a k) ≤
        μ * (min (max (y - B k) 0) (a k) - min (max (x - B k) 0) (a k)) := by
    intro k
    have hak : 0 ≤ a k := (amount_pos_get f k).le
    rcases lt_trichotomy (min (max (x - B k) 0) (a k)) (min (max (y - B k) 0) (a k))
      with h | h | h
    · have h1 : min (max (x - B k) 0) (a k) < a k := lt_of_lt_of_le h (min_le_right _ _)
      have h2 := phi_lt_a h1
      have hup' : f.IsUp x (some k) := by
        show x < (f.brk ((k : ℕ) + 1) : ℝ)
        rw [brk_succ_fin]; push_cast; exact h2
      have hc' : c k ≤ μ := hup _ hup'
      nlinarith
    · rw [h]; simp
    · have h0 : 0 < min (max (x - B k) 0) (a k) := lt_of_le_of_lt (phi_nonneg hak) h
      have h2 := phi_pos h0
      have hd' : f.IsDown x (some k) := h2
      have hc' : μ ≤ c k := hdown _ hd'
      nlinarith
  have tkey : (f.tail : ℝ) * max (y - B f.segs.length) 0 - f.tail * max (x - B f.segs.length) 0
      ≤ μ * (max (y - B f.segs.length) 0 - max (x - B f.segs.length) 0) := by
    have hd : (f.tail : ℝ) ≤ μ := hup none trivial
    rcases le_or_gt (max (x - B f.segs.length) 0) (max (y - B f.segs.length) 0) with h | h
    · nlinarith
    · have h0 : 0 < max (x - B f.segs.length) 0 := lt_of_le_of_lt (le_max_right _ _) h
      have hdn : f.IsDown x none := psi_pos h0
      have : μ ≤ f.tail := hdown none hdn
      nlinarith
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => key k)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  have e : μ * (∑ k : Fin f.segs.length, min (max (y - B k) 0) (a k) - ∑ k : Fin f.segs.length, min (max (x - B k) 0) (a k)) +
      μ * (max (y - B f.segs.length) 0 - max (x - B f.segs.length) 0) = μ * (y - x) := by
    rw [← mul_add]; congr 1; linarith
  linarith

theorem right_gain_aux (f : PLConcave) (x ε : ℝ) (hx : 0 ≤ x) (hε : 0 < ε)
    (σ : Option (Fin f.segs.length)) (hσ : f.IsUp x σ)
    (h1 : ∀ k : Fin f.segs.length, x < (f.brk k : ℝ) → x + ε < f.brk k)
    (h2 : x < (f.brk f.segs.length : ℝ) → x + ε < f.brk f.segs.length) :
    (f.pslope σ : ℝ) * ε ≤ f.eval (x + ε) - f.eval x := by
  rw [eval_closed, eval_closed]
  have hidy := clamp_sum_f f (x + ε)
  have hidx := clamp_sum_f f x
  rw [max_eq_left (show (0:ℝ) ≤ x + ε by linarith)] at hidy
  rw [max_eq_left hx] at hidx
  set s : ℝ := (f.pslope σ : ℝ) with hs
  set B : ℕ → ℝ := fun k => (f.brk k : ℝ) with hB
  set a : Fin f.segs.length → ℝ := fun k => ((f.segs.get k).2 : ℝ) with ha
  set c : Fin f.segs.length → ℝ := fun k => ((f.segs.get k).1 : ℝ) with hc
  have key : ∀ k : Fin f.segs.length,
      s * (min (max (x + ε - B k) 0) (a k) - min (max (x - B k) 0) (a k)) ≤
        c k * min (max (x + ε - B k) 0) (a k) - c k * min (max (x - B k) 0) (a k) := by
    intro k
    have hak : 0 ≤ a k := (amount_pos_get f k).le
    rw [← mul_sub]
    apply mul_le_of_pos_imp (sub_nonneg.2 (phi_mono (by linarith)))
    intro hΔ
    have hgt : B k < x + ε := by
      by_contra hc'
      rw [phi_zero_of_le (not_lt.1 hc') hak, phi_zero_of_le (by linarith) hak] at hΔ
      simp at hΔ
    have hBk : B k ≤ x := by
      by_contra hc'
      exact absurd (h1 k (not_le.1 hc')) (not_lt.2 hgt.le)
    have hlt : min (max (x - B k) 0) (a k) < a k := by
      have := min_le_right (max (x + ε - B k) 0) (a k); linarith
    have hxk : x < (f.brk ((k : ℕ) + 1) : ℝ) := by
      rw [brk_succ_fin]; push_cast; exact phi_lt_a hlt
    cases σ with
    | none =>
      show ((f.tail : ℚ) : ℝ) ≤ (((f.segs.get k).1 : ℚ) : ℝ)
      exact_mod_cast tail_le_get f k
    | some k' =>
      have hσ' : x < (f.brk ((k' : ℕ) + 1) : ℝ) := hσ
      have : (k : ℕ) < k' + 1 := lt_of_brk_lt f (lt_of_le_of_lt hBk hσ')
      show ((((f.segs.get k').1 : ℚ)) : ℝ) ≤ (((f.segs.get k).1 : ℚ) : ℝ)
      exact_mod_cast slope_anti f (show k ≤ k' from Fin.le_def.2 (by omega))
  have tkey : s * (max (x + ε - B f.segs.length) 0 - max (x - B f.segs.length) 0) ≤
      (f.tail : ℝ) * max (x + ε - B f.segs.length) 0 - f.tail * max (x - B f.segs.length) 0 := by
    rw [← mul_sub]
    apply mul_le_of_pos_imp (sub_nonneg.2 (max_le_max_right 0 (by linarith)))
    intro hΔ
    have hgt : B f.segs.length < x + ε := by
      by_contra hc'
      rw [max_eq_right (by linarith), max_eq_right (by linarith)] at hΔ
      simp at hΔ
    have hBl : B f.segs.length ≤ x := by
      by_contra hc'
      exact absurd (h2 (not_le.1 hc')) (not_lt.2 hgt.le)
    cases σ with
    | none => exact le_rfl
    | some k' =>
      exfalso
      have hσ' : x < (f.brk ((k' : ℕ) + 1) : ℝ) := hσ
      have := brk_fin_succ_le_len f k'
      have : (f.brk ((k' : ℕ) + 1) : ℝ) ≤ f.brk f.segs.length := by exact_mod_cast this
      simp only [hB] at hBl
      linarith
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => key k)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  have e : s * (∑ k : Fin f.segs.length, min (max (x + ε - B k) 0) (a k) - ∑ k : Fin f.segs.length, min (max (x - B k) 0) (a k)) +
      s * (max (x + ε - B f.segs.length) 0 - max (x - B f.segs.length) 0) = s * ε := by
    rw [← mul_add]; congr 1; linarith
  linarith

theorem left_loss_aux (f : PLConcave) (x ε : ℝ) (hε : 0 < ε) (hεx : ε ≤ x)
    (σ : Option (Fin f.segs.length)) (hσ : f.IsDown x σ)
    (h1 : ∀ k : Fin f.segs.length, (f.brk ((k : ℕ) + 1) : ℝ) < x →
      (f.brk ((k : ℕ) + 1) : ℝ) < x - ε) :
    f.eval x - f.eval (x - ε) ≤ (f.pslope σ : ℝ) * ε := by
  rw [eval_closed, eval_closed]
  have hidy := clamp_sum_f f x
  have hidx := clamp_sum_f f (x - ε)
  rw [max_eq_left (show (0:ℝ) ≤ x by linarith)] at hidy
  rw [max_eq_left (show (0:ℝ) ≤ x - ε by linarith)] at hidx
  set s : ℝ := (f.pslope σ : ℝ) with hs
  set B : ℕ → ℝ := fun k => (f.brk k : ℝ) with hB
  set a : Fin f.segs.length → ℝ := fun k => ((f.segs.get k).2 : ℝ) with ha
  set c : Fin f.segs.length → ℝ := fun k => ((f.segs.get k).1 : ℝ) with hc
  have key : ∀ k : Fin f.segs.length,
      c k * min (max (x - B k) 0) (a k) - c k * min (max (x - ε - B k) 0) (a k) ≤
        s * (min (max (x - B k) 0) (a k) - min (max (x - ε - B k) 0) (a k)) := by
    intro k
    have hak : 0 ≤ a k := (amount_pos_get f k).le
    rw [← mul_sub]
    apply mul_le_of_pos_imp (sub_nonneg.2 (phi_mono (by linarith)))
    intro hΔ
    have hlt : min (max (x - ε - B k) 0) (a k) < a k := by
      have := min_le_right (max (x - B k) 0) (a k); linarith
    have hxk : x - ε < (f.brk ((k : ℕ) + 1) : ℝ) := by
      rw [brk_succ_fin]; push_cast; exact phi_lt_a hlt
    have hle : x ≤ (f.brk ((k : ℕ) + 1) : ℝ) := by
      by_contra hc'
      exact absurd (h1 k (not_le.1 hc')) (not_lt.2 hxk.le)
    have hpos : 0 < min (max (x - B k) 0) (a k) :=
      lt_of_le_of_lt (phi_nonneg hak) (by linarith)
    have hBk := phi_pos hpos
    cases σ with
    | none =>
      exfalso
      have hσ' : (f.brk f.segs.length : ℝ) < x := hσ
      have := brk_fin_succ_le_len f k
      have : (f.brk ((k : ℕ) + 1) : ℝ) ≤ f.brk f.segs.length := by exact_mod_cast this
      linarith
    | some k' =>
      have hσ' : (f.brk k' : ℝ) < x := hσ
      have : (k' : ℕ) < k + 1 := lt_of_brk_lt f (lt_of_lt_of_le hσ' hle)
      show (((f.segs.get k).1 : ℚ) : ℝ) ≤ ((((f.segs.get k').1 : ℚ)) : ℝ)
      exact_mod_cast slope_anti f (show k' ≤ k from Fin.le_def.2 (by omega))
  have tkey : (f.tail : ℝ) * max (x - B f.segs.length) 0 - f.tail * max (x - ε - B f.segs.length) 0
      ≤ s * (max (x - B f.segs.length) 0 - max (x - ε - B f.segs.length) 0) := by
    rw [← mul_sub]
    apply mul_le_of_pos_imp (sub_nonneg.2 (max_le_max_right 0 (by linarith)))
    intro hΔ
    have hpos : 0 < max (x - B f.segs.length) 0 :=
      lt_of_le_of_lt (le_max_right _ _) (by linarith)
    cases σ with
    | none => exact le_rfl
    | some k' =>
      show ((f.tail : ℚ) : ℝ) ≤ (((f.segs.get k').1 : ℚ) : ℝ)
      exact_mod_cast tail_le_get f k'
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => key k)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  have e : s * (∑ k : Fin f.segs.length, min (max (x - B k) 0) (a k) - ∑ k : Fin f.segs.length, min (max (x - ε - B k) 0) (a k)) +
      s * (max (x - B f.segs.length) 0 - max (x - ε - B f.segs.length) 0) = s * ε := by
    rw [← mul_add]; congr 1; linarith
  linarith

lemma eventually_lt_within {c : ℝ} (hc : 0 < c) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c :=
  (eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds

theorem right_gain (f : PLConcave) (x : ℝ) (hx : 0 ≤ x)
    (σ : Option (Fin f.segs.length)) (hσ : f.IsUp x σ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (f.pslope σ : ℝ) * ε ≤ f.eval (x + ε) - f.eval x := by
  have hb : ∀ c : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), x < c → x + ε < c := by
    intro c
    by_cases h : x < c
    · filter_upwards [eventually_lt_within (sub_pos.2 h)] with ε hε _
      linarith
    · exact Filter.Eventually.of_forall (fun ε h' => absurd h' h)
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k : Fin f.segs.length, x < (f.brk k : ℝ) →
      x + ε < f.brk k := Filter.eventually_all.2 (fun k => hb _)
  filter_upwards [hall, hb (f.brk f.segs.length : ℝ), self_mem_nhdsWithin] with ε h1 h2 h3
  exact right_gain_aux f x ε hx h3 σ hσ h1 h2

lemma isDown_pos (f : PLConcave) (x : ℝ) (σ : Option (Fin f.segs.length))
    (hσ : f.IsDown x σ) : 0 < x := by
  cases σ with
  | none =>
    have hσ' : (f.brk f.segs.length : ℝ) < x := hσ
    have : (0 : ℝ) ≤ f.brk f.segs.length := by exact_mod_cast brk_nonneg f _
    linarith
  | some k =>
    have hσ' : (f.brk k : ℝ) < x := hσ
    have : (0 : ℝ) ≤ f.brk k := by exact_mod_cast brk_nonneg f _
    linarith

theorem left_loss (f : PLConcave) (x : ℝ)
    (σ : Option (Fin f.segs.length)) (hσ : f.IsDown x σ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), f.eval x - f.eval (x - ε) ≤ (f.pslope σ : ℝ) * ε := by
  have hx := isDown_pos f x σ hσ
  have hb : ∀ c : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), c < x → c < x - ε := by
    intro c
    by_cases h : c < x
    · filter_upwards [eventually_lt_within (sub_pos.2 h)] with ε hε _
      linarith
    · exact Filter.Eventually.of_forall (fun ε h' => absurd h' h)
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k : Fin f.segs.length,
      (f.brk ((k : ℕ) + 1) : ℝ) < x → (f.brk ((k : ℕ) + 1) : ℝ) < x - ε :=
    Filter.eventually_all.2 (fun k => hb _)
  filter_upwards [hall, eventually_lt_within hx, self_mem_nhdsWithin] with ε h1 h2 h3
  exact left_loss_aux f x ε h3 h2.le σ hσ h1

theorem up_down (f : PLConcave) (x : ℝ)
    (σ τ : Option (Fin f.segs.length)) (hσ : f.IsUp x σ) (hτ : f.IsDown x τ) :
    f.pslope σ ≤ f.pslope τ := by
  cases σ with
  | none =>
    cases τ with
    | none => exact le_rfl
    | some k' => exact tail_le_get f k'
  | some k =>
    have hσ' : x < (f.brk ((k : ℕ) + 1) : ℝ) := hσ
    cases τ with
    | none =>
      exfalso
      have hτ' : (f.brk f.segs.length : ℝ) < x := hτ
      have : (f.brk ((k : ℕ) + 1) : ℝ) ≤ f.brk f.segs.length := by
        exact_mod_cast brk_fin_succ_le_len f k
      linarith
    | some k' =>
      have hτ' : (f.brk k' : ℝ) < x := hτ
      have : (k' : ℕ) < k + 1 := lt_of_brk_lt f (lt_trans hτ' hσ')
      exact slope_anti f (show k' ≤ k from Fin.le_def.2 (by omega))

end PLCMarkets.Rationality.PLAux


theorem solution
    (f : PLCMarkets.Rationality.PLConcave) (x μ : ℝ) (hx : 0 ≤ x)
    (hup : ∀ σ, f.IsUp x σ → (f.pslope σ : ℝ) ≤ μ)
    (hdown : ∀ σ, f.IsDown x σ → μ ≤ (f.pslope σ : ℝ))
    (y : ℝ) (hy : 0 ≤ y) :
    f.eval y - f.eval x ≤ μ * (y - x) :=
  PLCMarkets.Rationality.PLAux.supergrad f x μ hx hup hdown y hy
