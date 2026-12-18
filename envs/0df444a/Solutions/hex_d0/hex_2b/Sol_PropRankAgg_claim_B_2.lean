-- Prove2me | solution 1 for PropRankAgg.claim_B_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:40:31.541268+00:00
-- url     : https://prove2.me/submissions/45af5409-1c5c-453e-ba96-95de968adb3c

import Mathlib
import Definitions.hex_69.hex_67.Def_PropRankAgg_SquaredKemeny
import Definitions.hex_92.hex_f5.Def_PropRankAgg_AppendixB

open ManipPotential PropRankAgg Finset

variable {n : ℕ}

private def above (o : Ranking (n+1)) := ((pairSet o).filter fun a => a.2 = 0).card
private def below (o : Ranking (n+1)) := ((pairSet o).filter fun a => a.1 = 0).card

private lemma splitZero (o : Ranking (n+1)) : above o + below o = n ∧ appB_d o = 1 + above o := by
  have ha : above o = (univ.filter fun x => o x < o 0).card := by
    apply card_bij (fun a _ => a.1)
    · rintro ⟨x,y⟩ h
      obtain ⟨h, rfl⟩ : (x,y) ∈ pairSet o ∧ y = 0 := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
    · simp only [mem_filter]
      grind
    · intro x hx
      exact ⟨(x,0), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩, rfl⟩
  have hb : below o = (univ.filter fun x => o 0 < o x).card := by
    apply card_bij (fun a _ => a.2)
    · rintro ⟨x,y⟩ h
      obtain ⟨h, rfl⟩ : (x,y) ∈ pairSet o ∧ x = 0 := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
    · simp only [mem_filter]
      grind
    · intro x hx
      exact ⟨(0,x), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩, rfl⟩
  rw [ha, hb]
  constructor
  · have h : (univ.filter (fun x => o x < o 0)).card + (univ.filter (fun x => o 0 < o x)).card =
        (univ.erase (0 : Fin (n+1))).card := by
      rw [← card_union_of_disjoint]
      · congr 1
        ext x
        simp
      · simp only [disjoint_left, mem_filter]
        exact fun x hx hy => (not_lt.mpr hx.2.le) hy.2
    simpa using h
  · unfold appB_d
    congr 2
    ext x
    simp only [mem_filter, mem_univ, true_and, Ranking.Prefers, Fin.val_eq_zero_iff]
    grind

private lemma revPref (x y : Fin (n+1)) : (appB_rstar _).Prefers x y ↔ y < x := by
  simp [Ranking.Prefers, appB_rstar]

private lemma secondPref (x y : Fin (n+1)) :
    (appB_r2 _).Prefers x y ↔ (x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ y < x) := by
  change (finRotate _ x.rev).val < (finRotate _ y.rev).val ↔ _
  rw [coe_finRotate, coe_finRotate]
  have hz : ((0 : Fin (n+1)) : ℕ) = 0 := rfl
  have rev (a : Fin (n+1)) : a.rev = Fin.last n ↔ a = 0 := by
    rw [Fin.ext_iff, Fin.val_rev, Fin.val_last]
    omega
  simp only [rev, Fin.val_rev]
  split_ifs <;> omega

private lemma pairCount (o : Ranking (n+1)) : (pairSet o).card = n + n.choose 2 := by
  have hc := card_product_filter_lt (s := (univ : Finset (Fin (n+1))))
  rw [card_univ, Fintype.card_fin, Nat.choose_succ_succ n 1, Nat.choose_one_right] at hc
  rw [← hc]
  apply card_equiv (Equiv.prodCongr o o)
  simp [pairSet]
  exact fun _ _ => Iff.rfl

private lemma distFilter (p o : Ranking (n+1)) :
    swapDist p o = ((pairSet o).filter fun a => p.Prefers a.2 a.1).card := by
  apply card_equiv (Equiv.prodComm _ _)
  simp [pairSet, and_comm]

private lemma counts (r3 r4 o : Ranking (n+1)) (h3 : AppBIsR3 r3) (h4 : AppBIsR4 r3 r4) :
    swapDist (appB_r1 _) o + below o + appB_delta o (appB_rstar _) = n + n.choose 2 ∧
    swapDist (appB_r2 _) o + below o = n + appB_delta o (appB_rstar _) ∧
    swapDist r3 o + swapDist r4 o = n.choose 2 + below o + below o := by
  have hp := pairCount o
  have hz := (splitZero o).1
  have hz0 : ((0 : Fin (n+1)) : ℕ) = 0 := rfl
  have hd : appB_delta o (appB_rstar _) =
      ((pairSet o).filter fun a => a.1 ≠ 0 ∧ a.2 ≠ 0 ∧ a.1 < a.2).card := by
    unfold appB_delta pairSet
    congr 1
    ext a
    simp only [mem_filter, revPref, ne_eq, Fin.val_eq_zero_iff]
    tauto
  rw [hd, distFilter, distFilter, distFilter, distFilter]
  constructor
  · rw [← hp]
    simp only [below, card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨x,y⟩ h
    have hne : x ≠ y := fun e => (show o x < o y from (mem_filter.mp h).2).ne (congrArg o e)
    split_ifs <;> simp only [Ranking.Prefers, appB_r1, Equiv.refl_apply] at * <;> omega
  constructor
  · suffices ((pairSet o).filter fun a => (appB_r2 _).Prefers a.2 a.1).card =
        above o + ((pairSet o).filter fun a => a.1 ≠ 0 ∧ a.2 ≠ 0 ∧ a.1 < a.2).card by omega
    simp only [above, card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨x,y⟩ h
    have hne : x ≠ y := fun e => (show o x < o y from (mem_filter.mp h).2).ne (congrArg o e)
    simp only [secondPref]
    split_ifs <;> omega
  · suffices swapDist r3 o + swapDist r4 o + above o = (pairSet o).card + below o by
      rw [distFilter, distFilter] at this
      omega
    rw [distFilter, distFilter]
    simp only [above, below, card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨x,y⟩ h
    have hne : x ≠ y := fun e => (show o x < o y from (mem_filter.mp h).2).ne (congrArg o e)
    have hne3 := r3.injective.ne hne
    have hlast3 := h3.1 0 rfl
    have hlast4 := h4.1 0 rfl
    have hne4 := r4.injective.ne hne
    by_cases hx : x = 0
    · subst x
      have ha : r3.Prefers y 0 := by unfold Ranking.Prefers; omega
      have hb : r4.Prefers y 0 := by unfold Ranking.Prefers; omega
      simp [ha, hb, Ne.symm hne]
    by_cases hy : y = 0
    · subst y
      have ha : ¬r3.Prefers 0 x := by unfold Ranking.Prefers; omega
      have hb : ¬r4.Prefers 0 x := by unfold Ranking.Prefers; omega
      simp [ha, hb, hx]
    simp only [h4.2 y x (by omega) (by omega)]
    split_ifs <;> simp only [Ranking.Prefers] at * <;> omega

private lemma starCounts (r3 r4 : Ranking (n+1)) (h3 : AppBIsR3 r3) (h4 : AppBIsR4 r3 r4) :
    let s := appB_rstar (n+1)
    swapDist (appB_r1 _) s = n + n.choose 2 ∧ swapDist (appB_r2 _) s = n ∧
    swapDist r3 s = appB_z (n+1) ∧ swapDist r4 s + appB_z (n+1) = n.choose 2 := by
  let s := appB_rstar (n+1)
  have hk : below s = 0 := by
    simp [below, pairSet, s, filter_filter, revPref, card_eq_zero, filter_eq_empty_iff]
    exact fun a b h e => (not_lt.mpr (Fin.zero_le b)) (e ▸ h)
  have hx : appB_delta s s = 0 := by
    rw [appB_delta, card_eq_zero, filter_eq_empty_iff]
    intro a _ h
    exact not_lt.mpr (show s a.1 < s a.2 from h.2.2.1).le h.2.2.2
  have hz : swapDist r3 s = appB_z (n+1) := by
    rw [← h3.2]
    unfold swapDist util
    congr 1
    ext a
    simp only [mem_filter, s, revPref]
    rfl
  have hc := counts r3 r4 s h3 h4
  dsimp only
  dsimp only [s] at hk hx hz hc
  omega

private lemma balance (T k u v z w : ℕ) (hz : z = T / 2) (hw : w + z = T)
    (hs : u + v = T + k + k) :
    (z : ℝ)^2 + (w : ℝ)^2 + 2 * T * k + 2 * (k : ℝ)^2 ≤ (u : ℝ)^2 + (v : ℝ)^2 := by
  have eq : (v : ℝ) = z + (w : ℝ) + 2 * k - u := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show v + u = z + w + 2 * k by omega)
  rw [eq, ← hw, Nat.cast_add]
  by_cases h : u ≤ z + k
  · have h1 : (u : ℝ) ≤ z + (k : ℝ) := by exact_mod_cast h
    have h2 : (u : ℝ) ≤ w + (k : ℝ) := by exact_mod_cast (show u ≤ w + k by omega)
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  · have h1 : (z : ℝ) + k ≤ u := by exact_mod_cast (show z + k ≤ u by omega)
    have h2 : (w : ℝ) + k ≤ u := by exact_mod_cast (show w + k ≤ u by omega)
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

private lemma gap (N T k x : ℝ) (hn : 4 ≤ N) (ht : 2*T = N*(N-1))
    (hk : 0 ≤ k) (hkk : k ≤ k^2) (hx : 0 ≤ x)
    (hc : 6 * (N+T-k-x)^2 + (5*N-2) * ((N-k+x)^2 + 2*T*k + 2*k^2) ≤
      6 * (N+T)^2 + (5*N-2) * N^2) : k + x = 0 := by
  have h₁ := mul_nonneg (show 0 ≤ N-4 by linarith) (sq_nonneg (x-k))
  have h₂ := mul_nonneg (show 0 ≤ N-4 by linarith) (sq_nonneg k)
  have h₃ := mul_nonneg (mul_nonneg (show 0 ≤ N-4 by linarith)
    (show 0 ≤ 5*N^2-3*N-12 by nlinarith)) hk
  have h₄ := mul_nonneg (mul_nonneg (show 0 ≤ N-4 by linarith)
    (show 0 ≤ 4*N+6 by linarith)) hx
  have bound : 6*k + 24*x ≤ 0 := by
    linear_combination hc + 5 * h₁ + 10 * h₂ + h₃ + h₄ + 54 * hkk +
      6 * sq_nonneg (2*x-k) + (6*x - (5*N-8)*k) * ht
  linarith

private lemma weight (hn : 4 ≤ n) :
    15 * (n : ℝ) * appB_w1 (n+1) = 6 ∧ 15 * (n : ℝ) * appB_w (n+1) = 5*n - 2 := by
  have h := Nat.add_one_mul_choose_eq n 1
  rw [Nat.choose_one_right] at h
  have he : ((n : ℝ)+1) * n = ((n+1).choose 2 : ℝ) * 2 := by exact_mod_cast h
  have hp : (0 : ℝ) < ((n+1).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n+1)
  have a : 15 * (n : ℝ) * appB_w1 (n+1) = 6 := by
    unfold appB_w1
    rw [Nat.cast_add, Nat.cast_one]
    field_simp
    linarith
  refine ⟨a, ?_⟩
  unfold appB_w
  linarith

private lemma scaledCost (hn : 4 ≤ n) (r3 r4 o : Ranking (n+1)) :
    15 * (n : ℝ) * sqkCost (appBProfile r3 r4) o =
    6 * (swapDist (appB_r1 _) o : ℝ)^2 + (5*(n : ℝ)-2) *
      ((swapDist (appB_r2 _) o : ℝ)^2 + (swapDist r3 o : ℝ)^2 + (swapDist r4 o : ℝ)^2) := by
  simp only [sqkCost, appBProfile, add_mul, ite_mul, zero_mul, sum_add_distrib,
    sum_ite_eq', mem_univ, if_true]
  rw [← (weight hn).1, ← (weight hn).2]
  ring

private lemma rigidity {m : ℕ} (hm : 5 ≤ m) (r3 r4 o : Ranking m) (h3 : AppBIsR3 r3)
    (h4 : AppBIsR4 r3 r4) (ho : IsSqKOutput (appBProfile r3 r4) o) :
    appB_delta o (appB_rstar m) = 0 ∧ appB_d o = m := by
  obtain _ | n := m
  · omega
  have hn : 4 ≤ n := by omega
  let s := appB_rstar (n+1)
  let x := appB_delta o s
  let k := below o
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 ≤ 5*(n : ℝ)-2 := by linarith
  have hc := mul_le_mul_of_nonneg_left (ho s) (show 0 ≤ 15 * (n : ℝ) by positivity)
  rw [scaledCost hn, scaledCost hn] at hc
  obtain ⟨a,b,c,d⟩ := starCounts r3 r4 h3 h4
  change swapDist (appB_r1 _) s = _ at a
  rw [a,b,c] at hc
  obtain ⟨e,f,g⟩ := counts r3 r4 o h3 h4
  have he : (swapDist (appB_r1 _) o : ℝ) = n + (n.choose 2 : ℝ) - k - x := by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, add_right_comm]
    exact_mod_cast e
  have hf : (swapDist (appB_r2 _) o : ℝ) = n - (k : ℝ) + x := by
    rw [sub_add_eq_add_sub, eq_sub_iff_add_eq]
    exact_mod_cast f
  have hz : appB_z (n+1) = n.choose 2 / 2 := by
    rw [Nat.choose_two_right, Nat.div_div_eq_div_mul]
    simp [appB_z]
  have hb := balance _ _ _ _ _ _ hz d g
  have ht : 2 * (n.choose 2 : ℝ) = n * ((n : ℝ)-1) := by
    have h := Nat.add_one_mul_choose_eq n 1
    rw [Nat.choose_one_right, Nat.choose_succ_succ' n 1, Nat.choose_one_right] at h
    have h' : ((n : ℝ)+1)*n = ((n : ℝ)+n.choose 2)*2 := by exact_mod_cast h
    linarith
  rw [he, hf, Nat.cast_add] at hc
  have hkk : (k : ℝ) ≤ (k : ℝ)^2 := by
    by_cases h : k = 0
    · simp [h]
    · have h' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith
  have hz' : (k : ℝ) + x = 0 := by
    apply gap _ _ _ _ hn' ht (by positivity) hkk (by positivity)
    change (appB_z (n+1) : ℝ)^2 + (swapDist r4 s : ℝ)^2 + 2 * n.choose 2 * k + 2 * (k : ℝ)^2 ≤ _ at hb
    linear_combination hc + (5*(n : ℝ)-2) * hb
  have hnat : k + x = 0 := by exact_mod_cast hz'
  have hsp := splitZero o
  unfold k x s at hnat
  omega

theorem solution (m : ℕ) (hm : m = 5 ∨ m = 6) (r3 r4 : Ranking m) (h3 : AppBIsR3 r3)
    (h4 : AppBIsR4 r3 r4) (o : Ranking m) (ho : IsSqKOutput (appBProfile r3 r4) o)
    (hΔ : (appB_delta o (appB_rstar m) : ℝ) ≤ ((m - 1).choose 2 : ℝ) / 2) :
    2 * (m : ℝ) / 3 < (appB_d o : ℝ) := by
  rw [(rigidity (by omega) r3 r4 o h3 h4 ho).2]
  have : (5 : ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
  linarith
