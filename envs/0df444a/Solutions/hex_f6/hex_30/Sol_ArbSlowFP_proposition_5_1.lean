-- Prove2me | solution 1 for ArbSlowFP.proposition_5_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:06:22.234022+00:00
-- url     : https://prove2.me/submissions/58ec643c-2407-4d5b-845c-5add6287e021

import Mathlib
import Definitions.hex_b8.hex_1a.Def_ArbSlowFP_rpsClockData

section
open Matrix

namespace ArbSlowFP.Dev.P51

theorem valid_iff_take {ι : Type*} (A : Matrix ι ι ℚ) (rank : ι → ℕ) :
    ∀ (w : List ι) (u : ι → ℚ),
      ValidFrom A rank u w ↔ ∀ h (hh : h < w.length), IsPriorityMax rank (scoreAfter A u (w.take h)) w[h] := by
  intro w
  induction w with
  | nil => intro u; simp [ValidFrom]
  | cons a w ih =>
    intro u
    simp only [ValidFrom]
    rw [ih]
    constructor
    · rintro ⟨h0, h1⟩ h hh
      cases h with
      | zero => simpa [scoreAfter] using h0
      | succ h =>
        have := h1 h (by simpa using hh)
        simpa [scoreAfter] using this
    · intro H
      refine ⟨?_, fun h hh => ?_⟩
      · have h0 := H 0 (by simp)
        rw [List.getElem_cons_zero] at h0
        simpa [scoreAfter] using h0
      · have := H (h + 1) (by simpa using hh)
        simpa [scoreAfter] using this

theorem score_counts {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ) (w : List ι)
    (u : ι → ℚ) (i : ι) :
    scoreAfter A u w i = u i + ∑ a, (w.count a : ℚ) * A i a := by
  induction w generalizing u with
  | nil => simp [scoreAfter]
  | cons b w ih =>
    simp only [scoreAfter, List.foldl_cons] at *
    rw [ih]
    simp only [play, List.count_cons]
    have : ∑ x, ((w.count x + if (b == x) = true then 1 else 0 : ℕ) : ℚ) * A i x
        = ∑ x, (w.count x : ℚ) * A i x + A i b := by
      simp [add_mul, Finset.sum_add_distrib, beq_iff_eq]
    rw [this]; ring

theorem take_W (q h : ℕ) : (rpsW q).take h =
    List.replicate (min h (3 * q + 5)) 0 ++ List.replicate (min (h - (3 * q + 5)) (3 * q + 6)) 1 ++
      List.replicate (min (h - (3 * q + 5 + (3 * q + 6))) (3 * q + 7)) 2 := by
  simp [rpsW, List.take_append, List.take_replicate, List.length_replicate]
  congr 1; omega

theorem binom2 (q : ℕ) : binomBasis 2 (q : ℤ) = ![1, (q : ℚ)] := by
  ext j
  fin_cases j <;> simp [binomBasis, Ring.choose_zero_right, Ring.choose_one_right]

theorem r_eq (q : ℕ) : rpsClockData.r q = ![1 + (q : ℚ), -11 / 3 - 2 * q, 2 / 3 + q] := by
  ext i
  simp only [ClockData.r, binom2, rpsClockData, rpsR, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> simp <;> ring

theorem score_take (q h : ℕ) :
    scoreAfter rpsA (rpsClockData.r q) ((rpsW q).take h) =
      ![1 + (q : ℚ) - (min (h - (3 * q + 5)) (3 * q + 6) : ℕ)
          + (min (h - (3 * q + 5 + (3 * q + 6))) (3 * q + 7) : ℕ),
        -11 / 3 - 2 * q + (min h (3 * q + 5) : ℕ) - (min (h - (3 * q + 5 + (3 * q + 6))) (3 * q + 7) : ℕ),
        2 / 3 + (q : ℚ) - (min h (3 * q + 5) : ℕ) + (min (h - (3 * q + 5)) (3 * q + 6) : ℕ)] := by
  ext i
  rw [score_counts, take_W, r_eq]
  simp only [List.count_append, List.count_replicate, Fin.sum_univ_three, rpsA]
  fin_cases i <;> simp <;> ring

theorem sA (q h : ℕ) (hh : h ≤ 3 * q + 5) :
    scoreAfter rpsA (rpsClockData.r q) ((rpsW q).take h) =
      ![1 + (q : ℚ), -11 / 3 - 2 * q + h, 2 / 3 + (q : ℚ) - h] := by
  rw [score_take]
  have e1 : min h (3 * q + 5) = h := by omega
  have e2 : min (h - (3 * q + 5)) (3 * q + 6) = 0 := by omega
  have e3 : min (h - (3 * q + 5 + (3 * q + 6))) (3 * q + 7) = 0 := by omega
  rw [e1, e2, e3]; simp

theorem sB (q h : ℕ) (h1 : 3 * q + 5 ≤ h) (h2 : h ≤ 6 * q + 11) :
    scoreAfter rpsA (rpsClockData.r q) ((rpsW q).take h) =
      ![1 + (q : ℚ) - (h - (3 * q + 5) : ℕ), q + 4 / 3, -2 * q - 13 / 3 + (h - (3 * q + 5) : ℕ)] := by
  rw [score_take]
  have e1 : min h (3 * q + 5) = 3 * q + 5 := by omega
  have e2 : min (h - (3 * q + 5)) (3 * q + 6) = h - (3 * q + 5) := by omega
  have e3 : min (h - (3 * q + 5 + (3 * q + 6))) (3 * q + 7) = 0 := by omega
  rw [e1, e2, e3]
  ext i; fin_cases i <;> simp <;> push_cast <;> ring

theorem sC (q h : ℕ) (h1 : 6 * q + 11 ≤ h) (h2 : h ≤ 9 * q + 18) :
    scoreAfter rpsA (rpsClockData.r q) ((rpsW q).take h) =
      ![-2 * (q : ℚ) - 5 + (h - (6 * q + 11) : ℕ), q + 4 / 3 - (h - (6 * q + 11) : ℕ), q + 5 / 3] := by
  rw [score_take]
  have e1 : min h (3 * q + 5) = 3 * q + 5 := by omega
  have e2 : min (h - (3 * q + 5)) (3 * q + 6) = 3 * q + 6 := by omega
  have e3 : min (h - (3 * q + 5 + (3 * q + 6))) (3 * q + 7) = h - (6 * q + 11) := by omega
  rw [e1, e2, e3]
  ext i; fin_cases i <;> simp <;> push_cast <;> ring

theorem W_len (q : ℕ) : (rpsW q).length = 9 * q + 18 := by
  simp [rpsW]; ring

theorem W_get0 (q h : ℕ) (hh : h < (rpsW q).length) (h1 : h < 3 * q + 5) : (rpsW q)[h] = 0 := by
  simp [rpsW, List.getElem_append]
  omega

theorem W_get1 (q h : ℕ) (hh : h < (rpsW q).length) (h1 : 3 * q + 5 ≤ h) (h2 : h < 6 * q + 11) :
    (rpsW q)[h] = 1 := by
  simp [rpsW, List.getElem_append]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem W_get2 (q h : ℕ) (hh : h < (rpsW q).length) (h1 : 6 * q + 11 ≤ h) :
    (rpsW q)[h] = 2 := by
  simp [rpsW, List.getElem_append]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- unique max along the word, in the three phases. -/
theorem uniq (q : ℕ) (hq : 1 ≤ q) (h : ℕ) (hh : h < (rpsW q).length) :
    IsUniqueMax (scoreAfter rpsA (rpsClockData.r q) ((rpsW q).take h)) ((rpsW q)[h]) := by
  have hl := W_len q
  rw [hl] at hh
  have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
  by_cases c1 : h < 3 * q + 5
  · rw [W_get0 q h (by omega) c1, sA q h c1.le]
    have : (h : ℚ) + 1 ≤ 3 * q + 5 := by exact_mod_cast c1
    intro i hi; fin_cases i <;> simp at hi ⊢ <;> linarith
  · by_cases c2 : h < 6 * q + 11
    · rw [W_get1 q h (by omega) (by omega) c2, sB q h (by omega) c2.le]
      have : (h : ℚ) + 1 ≤ 6 * q + 11 := by exact_mod_cast c2
      have h3 : ((h - (3 * q + 5) : ℕ) : ℚ) = h - (3 * q + 5) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h4 : (3 * q + 5 : ℚ) ≤ h := by exact_mod_cast (by omega : 3 * q + 5 ≤ h)
      intro i hi; fin_cases i <;> simp at hi ⊢ <;> rw [h3] <;> linarith
    · rw [W_get2 q h (by omega) (by omega), sC q h (by omega) hh.le]
      have : (h : ℚ) + 1 ≤ 9 * q + 18 := by exact_mod_cast hh
      have h3 : ((h - (6 * q + 11) : ℕ) : ℚ) = h - (6 * q + 11) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h4 : (6 * q + 11 : ℚ) ≤ h := by exact_mod_cast (by omega : 6 * q + 11 ≤ h)
      intro i hi; fin_cases i <;> simp at hi ⊢ <;> rw [h3] <;> linarith

theorem uniq_priority {u : Fin 3 → ℚ} {a : Fin 3} (h : IsUniqueMax u a) :
    IsPriorityMax (fun i : Fin 3 => (i : ℕ)) u a := by
  constructor
  · intro i
    by_cases e : i = a
    · rw [e]
    · exact (h i e).le
  · intro i hi
    by_cases e : i = a
    · rw [e]
    · exact absurd hi (h i e).ne

theorem height_ge (u : Fin 3 → ℚ) (i : Fin 3) : u i ≤ height u :=
  Finset.le_sup' u (Finset.mem_univ i)

theorem tc1 (q h : ℕ) : ((rpsW q).take h).count 1 = min (h - (3 * q + 5)) (3 * q + 6) := by
  rw [take_W]; simp [List.count_append, List.count_replicate]

theorem tc2 (q h : ℕ) : ((rpsW q).take h).count 2 = min (h - (3 * q + 5 + (3 * q + 6))) (3 * q + 7) := by
  rw [take_W]; simp [List.count_append, List.count_replicate]

theorem count_drop (q h : ℕ) (i : Fin 3) :
    (((rpsW q).drop h).count i : ℚ) = ((rpsW q).count i : ℚ) - (((rpsW q).take h).count i : ℚ) := by
  have := congrArg (List.count i) (List.take_append_drop h (rpsW q))
  rw [List.count_append] at this
  have : ((rpsW q).count i : ℚ) = ((rpsW q).take h).count i + ((rpsW q).drop h).count i := by
    exact_mod_cast this.symm
  linarith

theorem wc_full (q : ℕ) : (rpsW q).count 0 = 3 * q + 5 ∧ (rpsW q).count 1 = 3 * q + 6 ∧
    (rpsW q).count 2 = 3 * q + 7 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [rpsW, List.count_append, List.count_replicate]

theorem margin (q : ℕ) (hq : 1 ≤ q) (h : ℕ) (hh : h < (rpsW q).length) :
    (1 : ℚ) ≤ height (scoreAfter rpsA (rpsClockData.r q) ((rpsW q).take h))
      - scoreAfter rpsA (rpsClockData.r q) ((rpsW q).take h) 0
      + rpsClockData.v ⬝ᵥ wordCount ((rpsW q).drop h) := by
  have hl := W_len q
  rw [hl] at hh
  obtain ⟨f0, f1, f2⟩ := wc_full q
  have hv : rpsClockData.v ⬝ᵥ wordCount ((rpsW q).drop h)
      = -(wordCount ((rpsW q).drop h) 1) + wordCount ((rpsW q).drop h) 2 := by
    simp [dotProduct, Fin.sum_univ_three, rpsClockData]
  rw [hv]
  simp only [wordCount]
  rw [count_drop, count_drop, f1, f2]
  have t1 := tc1 q h
  have t2 := tc2 q h
  have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
  have hge := height_ge (scoreAfter rpsA (rpsClockData.r q) ((rpsW q).take h))
  by_cases c1 : h < 3 * q + 5
  · rw [sA q h c1.le] at hge ⊢
    have := hge 0
    have e1 : min (h - (3 * q + 5)) (3 * q + 6) = 0 := by omega
    have e2 : min (h - (3 * q + 5 + (3 * q + 6))) (3 * q + 7) = 0 := by omega
    rw [t1, t2, e1, e2]
    simp at this ⊢; push_cast; linarith
  · by_cases c2 : h < 6 * q + 11
    · rw [sB q h (by omega) c2.le] at hge ⊢
      have := hge 1
      have e1 : min (h - (3 * q + 5)) (3 * q + 6) = h - (3 * q + 5) := by omega
      have e2 : min (h - (3 * q + 5 + (3 * q + 6))) (3 * q + 7) = 0 := by omega
      rw [t1, t2, e1, e2]
      have h3 : ((h - (3 * q + 5) : ℕ) : ℚ) = h - (3 * q + 5) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      simp at this ⊢; rw [h3] at this ⊢; push_cast; nlinarith
    · rw [sC q h (by omega) (by omega)] at hge ⊢
      have := hge 2
      have e1 : min (h - (3 * q + 5)) (3 * q + 6) = 3 * q + 6 := by omega
      have e2 : min (h - (3 * q + 5 + (3 * q + 6))) (3 * q + 7) = h - (6 * q + 11) := by omega
      rw [t1, t2, e1, e2]
      have h3 : ((h - (6 * q + 11) : ℕ) : ℚ) = h - (6 * q + 11) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h5 : (h : ℚ) + 1 ≤ 9 * q + 18 := by exact_mod_cast hh
      simp at this ⊢; rw [h3] at this ⊢; push_cast; nlinarith

theorem c_eq (q : ℕ) : rpsClockData.c q = ![5 + 3 * (q : ℚ), 6 + 3 * q, 7 + 3 * q] := by
  ext i
  simp only [ClockData.c, binom2, rpsClockData, rpsC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> simp <;> ring

theorem remaining (q : ℕ) (hq : 1 ≤ q) (h : ℕ) (hh : h ≤ (rpsW q).length) :
    (q : ℚ) + 1 ≤ height (scoreAfter rpsA (rpsClockData.r q) ((rpsW q).take h)) := by
  have hl := W_len q
  rw [hl] at hh
  have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
  have hge := height_ge (scoreAfter rpsA (rpsClockData.r q) ((rpsW q).take h))
  by_cases c1 : h < 3 * q + 5
  · rw [sA q h c1.le] at hge ⊢
    have := hge 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
    linarith
  · by_cases c2 : h < 6 * q + 11
    · rw [sB q h (by omega) c2.le] at hge ⊢
      have := hge 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
      linarith
    · rw [sC q h (by omega) (by omega)] at hge ⊢
      have := hge 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
      linarith

theorem C_rank : rpsClockData.C.rank = 2 := by
  have hle : rpsClockData.C.rank ≤ 2 := by
    simpa using Matrix.rank_le_width rpsClockData.C
  let L : Matrix (Fin 2) (Fin 3) ℚ := !![-1, 1, 0; 2, -5 / 3, 0]
  have hL : L * rpsClockData.C = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, Matrix.mul_apply, Fin.sum_univ_three, rpsClockData, rpsC] <;> norm_num
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ).rank ≤ rpsClockData.C.rank := by
    rw [← hL]; exact Matrix.rank_mul_le_right _ _
  rw [Matrix.rank_one] at h1
  simp at h1
  omega

end ArbSlowFP.Dev.P51

namespace ArbSlowFP

open Dev.P51 in
theorem chk_proposition_5_1 :
    IsClock rpsClockData ∧
    Fintype.card (Option (Fin 3)) = 4 ∧
    ∀ q, 1 ≤ q → ∀ h (hh : h < (rpsW q).length),
      IsUniqueMax (scoreAfter rpsA (rpsClockData.r q) ((rpsW q).take h)) ((rpsW q)[h]) := by
  refine ⟨?_, by simp, fun q hq h hh => uniq q hq h hh⟩
  have hAskew : rpsClockData.Aᵀ = -rpsClockData.A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rpsClockData, rpsA]
  exact {
    two_le := le_refl 2
    skew := hAskew
    rank_inj := Fin.val_injective
    C_int := by
      intro i j
      refine ⟨(rpsClockData.C i j).num, ?_⟩
      fin_cases i <;> fin_cases j <;> simp [rpsClockData, rpsC]
    Q_pos := le_refl 1
    δ0_pos := by simp [rpsClockData]
    Ak_nonneg := by simp [rpsClockData]
    Qhat_computable := Computable.const 1
    valid := by
      intro q hq
      rw [valid_iff_take]
      intro h hh
      exact uniq_priority (uniq q hq h hh)
    counts := by
      intro q hq
      obtain ⟨f0, f1, f2⟩ := wc_full q
      refine ⟨?_, ?_⟩
      · rw [c_eq]; ext i
        fin_cases i <;> simp [wordCount, rpsClockData, f0, f1, f2] <;> ring
      · intro i; rw [c_eq]
        fin_cases i <;> simp <;> positivity
    exit := by
      intro q hq
      have hl := W_len q
      have := sC q (9 * q + 18) (by omega) le_rfl
      have hid : (rpsW q).take (9 * q + 18) = rpsW q := List.take_of_length_le (by omega)
      rw [hid] at this
      have e : (9 * q + 18 - (6 * q + 11) : ℕ) = 3 * q + 7 := by omega
      rw [e] at this
      show scoreAfter rpsA (rpsClockData.r q) (rpsW q) = _
      rw [this, r_eq]
      ext i; fin_cases i <;> simp <;> push_cast <;> ring
    AC_eq := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, rpsClockData, rpsA, rpsC, rpsR, shiftN] <;> norm_num
    C_rank := Dev.P51.C_rank
    chi_last := by simp [rpsClockData, lastCoef, rpsR]
    entry := by
      intro q hq
      refine ⟨List.replicate (3 * q + 3) 0 ++ List.replicate (3 * q + 6) 1 ++
        List.replicate (3 * q + 7) 2, ?_⟩
      simp only [rpsClockData, rpsW, show 3 * q + 5 = (3 * q + 3) + 1 + 1 from rfl,
        List.replicate_succ]
      simp
    v_b := by simp [rpsClockData]
    vC_eq := by
      ext j
      fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, rpsClockData, rpsC, e0Row] <;> norm_num
    prefix_margin := by
      intro q hq h hh
      have := margin q hq h hh
      simpa [rpsClockData] using this
    entry_ineq := by
      intro q hq i hi
      have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
      rw [r_eq]
      fin_cases i <;> simp [rpsClockData, rpsA] at hi ⊢ <;> linarith
    Qhat_ge := by intro a b; simp [rpsClockData]
    remaining := by
      intro a b q hq h hh
      have hq1 : 1 ≤ q := by simpa [rpsClockData] using hq
      have := remaining q hq1 h hh
      have hchi : rpsClockData.chiAt (q + 1) = (q : ℚ) + 2 := by
        simp only [ClockData.chiAt, binom2]
        simp [rpsClockData, rpsR, dotProduct, Fin.sum_univ_two]
        ring
      rw [hchi]
      have hlen : (h : ℚ) ≤ (rpsW q).length := by exact_mod_cast hh
      have hnn : (0 : ℚ) ≤ ((a : ℚ) + 1) / ((b : ℚ) + 1) * (((rpsW q).length : ℚ) - h) := by
        apply mul_nonneg (by positivity); linarith
      show (q : ℚ) + 2 - height (scoreAfter rpsA (rpsClockData.r q) ((rpsW q).take h)) ≤
        ((a : ℚ) + 1) / ((b : ℚ) + 1) * (((rpsW q).length : ℚ) - h) + 1
      linarith }

end ArbSlowFP
end

theorem solution : type_of% @ArbSlowFP.chk_proposition_5_1 := @ArbSlowFP.chk_proposition_5_1
