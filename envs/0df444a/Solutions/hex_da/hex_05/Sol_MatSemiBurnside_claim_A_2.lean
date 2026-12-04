-- Prove2me | solution 1 for MatSemiBurnside.claim_A_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:12:40.387917+00:00
-- url     : https://prove2.me/submissions/bdb8ae2d-106b-4564-8d57-52bbd0fbbe6e

import Mathlib
import Definitions.hex_3c.hex_be.Def_MatSemiBurnside_rowKer

open MatSemiBurnside

lemma cA2_rank_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) :
    A.rank = Module.finrank ℚ (rowIm A) := by
  have : A.transpose.mulVecLin = Matrix.vecMulLinear A := by
    apply LinearMap.ext; intro v; simp
  rw [← Matrix.rank_transpose, Matrix.rank, rowIm, this]

lemma cA2_im_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℚ) :
    rowIm (A * B) = (rowIm A).map (Matrix.vecMulLinear B) := by
  have : Matrix.vecMulLinear (A * B) = (Matrix.vecMulLinear B).comp (Matrix.vecMulLinear A) := by
    apply LinearMap.ext; intro v; simp [Matrix.vecMul_vecMul]
  rw [rowIm, rowIm, this, LinearMap.range_comp]

lemma cA2_im_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℚ) : rowIm (A * B) ≤ rowIm B := by
  rw [cA2_im_mul]; exact LinearMap.map_le_range

lemma cA2_ker_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℚ) : rowKer A ≤ rowKer (A * B) := by
  intro v hv
  simp only [rowKer, LinearMap.mem_ker, Matrix.vecMulLinear_apply] at hv ⊢
  rw [← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul]

lemma cA2_im_eq {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℚ) (h : (A * B).rank = B.rank) :
    rowIm (A * B) = rowIm B := by
  apply Submodule.eq_of_le_of_finrank_eq (cA2_im_le A B)
  rw [← cA2_rank_eq, ← cA2_rank_eq, h]

lemma cA2_ker_finrank {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) :
    Module.finrank ℚ (rowKer A) + A.rank = Module.finrank ℚ (Fin d → ℚ) := by
  rw [cA2_rank_eq, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker (Matrix.vecMulLinear A)

lemma cA2_ker_eq {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℚ) (h : (A * B).rank = A.rank) :
    rowKer (A * B) = rowKer A := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (cA2_ker_le A B)
  have h1 := cA2_ker_finrank A
  have h2 := cA2_ker_finrank (A * B)
  omega

theorem solution {d : ℕ} (hd : 0 < d) (r k : ℕ) (hk : 1 ≤ k) (a : Fin k → Matrix (Fin d) (Fin d) ℚ) :
    (((∀ i, (a i).rank = r) → (((List.finRange k).map a).prod.rank = r) →
      ∀ i j : Fin k, i ≤ j →
        let p := ((((List.finRange k).drop i.val).take (j.val + 1 - i.val)).map a).prod
        p.rank = r ∧ MatSemiBurnside.rowKer p = MatSemiBurnside.rowKer (a i) ∧
          MatSemiBurnside.rowIm p = MatSemiBurnside.rowIm (a j)) ∧
    ((∀ i, (a i).rank = r) →
      (∀ i : Fin k, ∀ hi : i.val + 1 < k, (a i * a ⟨i.val + 1, hi⟩).rank = r) →
      ((List.finRange k).map a).prod.rank = r)) := by
  refine ⟨?_, ?_⟩
  · intro ha hP i j hij
    intro p
    set n := j.val + 1 - i.val with hn
    set s := ((List.finRange k).drop i.val).take n with hs
    have hij' : i.val ≤ j.val := hij
    have hlen : s.length = n := by
      simp only [hs, List.length_take, List.length_drop, List.length_finRange]; omega
    have hne : s ≠ [] := by
      intro h; have := congrArg List.length h; simp [hlen] at this; omega
    have h0 : s[0]'(by omega) = i := by
      ext; simp [hs]
    have hl : s[n - 1]'(by omega) = j := by
      ext; simp [hs]; omega
    -- rank bound from the whole product
    have hfull : ((List.finRange k).map a).prod =
        (((List.finRange k).take i.val).map a).prod * (p *
          ((((List.finRange k).drop i.val).drop n).map a).prod) := by
      conv_lhs => rw [← List.take_append_drop i.val (List.finRange k),
        ← List.take_append_drop n ((List.finRange k).drop i.val)]
      simp only [List.map_append, List.prod_append, p]
      rfl
    -- p = a i * q and p = q' * a j
    have hp1 : ∃ q, p = a i * q := by
      refine ⟨(s.tail.map a).prod, ?_⟩
      have : s = s.head hne :: s.tail := (List.cons_head_tail hne).symm
      have hh : s.head hne = i := by rw [List.head_eq_getElem]; exact h0
      show (s.map a).prod = _
      conv_lhs => rw [this]
      simp [hh]
    have hp2 : ∃ q, p = q * a j := by
      refine ⟨(s.dropLast.map a).prod, ?_⟩
      have : s = s.dropLast ++ [s.getLast hne] := (List.dropLast_append_getLast hne).symm
      have hh : s.getLast hne = j := by
        rw [List.getLast_eq_getElem]; simp only [hlen]; exact hl
      show (s.map a).prod = _
      conv_lhs => rw [this]
      simp [hh]
    obtain ⟨q1, hq1⟩ := hp1
    obtain ⟨q2, hq2⟩ := hp2
    have hpr : p.rank = r := by
      apply le_antisymm
      · rw [hq1, ← ha i]; exact Matrix.rank_mul_le_left _ _
      · rw [← hP, hfull]
        exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    refine ⟨hpr, ?_, ?_⟩
    · rw [hq1]; apply cA2_ker_eq; rw [← hq1, hpr, ha]
    · rw [hq2]; apply cA2_im_eq; rw [← hq2, hpr, ha]
  · intro ha hadj
    have key : ∀ m (hm : m < k), (((List.finRange k).take (m + 1)).map a).prod.rank = r ∧
        rowIm (((List.finRange k).take (m + 1)).map a).prod = rowIm (a ⟨m, hm⟩) := by
      intro m
      induction m with
      | zero =>
        intro hm
        have : (List.finRange k).take 1 = [⟨0, hm⟩] := by
          apply List.ext_getElem <;> simp; omega
        simp [this, ha]
      | succ m ih =>
        intro hm
        obtain ⟨_, hi⟩ := ih (by omega)
        have ht : (List.finRange k).take (m + 1 + 1) =
            (List.finRange k).take (m + 1) ++ [⟨m + 1, hm⟩] := by
          apply List.ext_getElem
          · simp; omega
          · intro t h1 h2
            simp only [List.length_take, List.length_finRange] at h1
            by_cases ht : t < m + 1
            · rw [List.getElem_append_left (by simp; omega)]; simp
            · rw [List.getElem_append_right (by simp; omega)]; ext; simp; omega
        have hr : ((((List.finRange k).take (m + 1)).map a).prod * a ⟨m + 1, hm⟩).rank = r := by
          have e1 := cA2_rank_eq ((((List.finRange k).take (m + 1)).map a).prod * a ⟨m + 1, hm⟩)
          have e2 := cA2_rank_eq (a ⟨m, by omega⟩ * a ⟨m + 1, hm⟩)
          rw [cA2_im_mul] at e1 e2
          rw [e1, hi, ← e2]
          exact hadj ⟨m, by omega⟩ hm
        rw [ht, List.map_append, List.prod_append]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        refine ⟨hr, cA2_im_eq _ _ ?_⟩
        rw [hr, ha]
    have := (key (k - 1) (by omega)).1
    rwa [show k - 1 + 1 = k by omega, List.take_of_length_le (by simp)] at this
