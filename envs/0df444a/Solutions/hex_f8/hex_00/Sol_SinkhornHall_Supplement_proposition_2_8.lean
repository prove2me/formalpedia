-- Prove2me | solution 1 for SinkhornHall.Supplement.proposition_2_8
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:01:40.133077+00:00
-- url     : https://prove2.me/submissions/afc4b5fd-f85a-448a-b628-e926b963682c

import Mathlib
import Definitions.hex_14.hex_24.Def_SinkhornHall_Model
import Definitions.hex_db.hex_e9.Def_SinkhornHall_Analysis
import Definitions.hex_b8.hex_23.Def_SinkhornHall_Supplement_KL

open Finset Filter Topology

open SinkhornHall
open SinkhornHall.Supplement

/-- **Proposition 2.8 (three-, four- and five-point properties).**
Hayashi–Hirai–Sakabe, arXiv:2204.07425v2, Proposition 2.8, p.8 (proof in Appendix A, p.20):
"For M ∈ R, N ∈ C, the following hold:
(3-point property) D(N‖N_k) + D(N_k‖M_{k−1}) = D(N‖M_{k−1}).
(4-point property) D(N‖M_k) ≤ D(N‖N_k) + D(N‖M).
(5-point property) D(N_k‖M_{k−1}) + D(N‖M_k) ≤ D(N‖M) + D(N‖M_{k−1})."

Setting of §2 (pp.4–5, p.8): `A` is a nonnegative `n × m` matrix with neither zero rows nor
zero columns, `r`, `c` are positive vectors, `R := Σ r_i`, `C := Σ c_j`; `R = C` is not assumed.
`(M_k, N_k)` is the Sinkhorn sequence (2.6): `N_0 = C(A)`, `M_k = R(N_k)`, `N_{k+1} = C(M_k)`.

**Formalization Note.** `D` is `matKL` (valued in `EReal`, `⊤` when some `M_ij = 0 < N_ij`).
The 3- and 5-point properties involve `M_{k−1}`, so they are stated for `k ≥ 1`, written with
`k + 1` in place of `k`; the 4-point property is stated for every `k ≥ 0`. -/
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) (hcol : ∀ j, ∃ i, 0 < A i j) (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j)
    (M N : Matrix ι κ ℝ) (hM : M ∈ rowSpace A r) (hN : N ∈ colSpace A c) :
    (∀ k : ℕ, matKL N (sinkhornN A r c (k + 1)) +
        matKL (sinkhornN A r c (k + 1)) (sinkhornM A r c k) = matKL N (sinkhornM A r c k)) ∧
    (∀ k : ℕ, matKL N (sinkhornM A r c k) ≤ matKL N (sinkhornN A r c k) + matKL N M) ∧
    (∀ k : ℕ, matKL (sinkhornN A r c (k + 1)) (sinkhornM A r c k) +
        matKL N (sinkhornM A r c (k + 1)) ≤ matKL N M + matKL N (sinkhornM A r c k)) := by
          classical
          let L : Matrix ι κ ℝ → Matrix ι κ ℝ → ℝ :=
            fun P Q => ∑ i, ∑ j, P i j * Real.log (P i j / Q i j)
          have hKL : ∀ P Q : Matrix ι κ ℝ, (∀ i j, 0 < P i j → 0 < Q i j) →
              matKL P Q = ((L P Q : ℝ) : EReal) := by
            intro P Q h
            unfold matKL SinkhornHall.klDiv
            rw [if_neg]
            · simp only [L]; rw [Fintype.sum_prod_type]
            · rintro ⟨⟨i, j⟩, h1, h2⟩
              have := h i j h2
              simp only at h1 this
              linarith
          have hKLtop : ∀ P Q : Matrix ι κ ℝ, (∃ i j, Q i j = 0 ∧ 0 < P i j) → matKL P Q = ⊤ := by
            intro P Q ⟨i, j, h1, h2⟩
            unfold matKL SinkhornHall.klDiv
            rw [if_pos ⟨(i, j), h1, h2⟩]
          let Good : Matrix ι κ ℝ → Prop := fun X => ∀ i j, 0 ≤ X i j ∧ (0 < X i j ↔ 0 < A i j)
          have goodA : Good A := fun i j => ⟨hA i j, Iff.rfl⟩
          have goodRow : ∀ X, Good X → Good (rowNormMat r X) ∧ ∀ i, ∑ j, rowNormMat r X i j = r i := by
            intro X hX
            have hp : ∀ i, 0 < ∑ j, X i j := by
              intro i
              obtain ⟨j, hj⟩ := hrow i
              exact lt_of_lt_of_le ((hX i j).2.2 hj)
                (Finset.single_le_sum (fun j _ => (hX i j).1) (Finset.mem_univ j))
            refine ⟨fun i j => ?_, fun i => ?_⟩
            · have h1 : 0 < r i / ∑ j', X i j' := div_pos (hr i) (hp i)
              simp only [rowNormMat]
              refine ⟨mul_nonneg h1.le (hX i j).1, ?_⟩
              rw [mul_pos_iff_of_pos_left h1]; exact (hX i j).2
            · simp only [rowNormMat]
              rw [← Finset.mul_sum, div_mul_cancel₀ _ (hp i).ne']
          have goodCol : ∀ X, Good X → Good (colNormMat c X) ∧ ∀ j, ∑ i, colNormMat c X i j = c j := by
            intro X hX
            have hp : ∀ j, 0 < ∑ i, X i j := by
              intro j
              obtain ⟨i, hi⟩ := hcol j
              exact lt_of_lt_of_le ((hX i j).2.2 hi)
                (Finset.single_le_sum (fun i _ => (hX i j).1) (Finset.mem_univ i))
            refine ⟨fun i j => ?_, fun j => ?_⟩
            · have h1 : 0 < c j / ∑ i', X i' j := div_pos (hc j) (hp j)
              simp only [colNormMat]
              refine ⟨mul_nonneg h1.le (hX i j).1, ?_⟩
              rw [mul_pos_iff_of_pos_left h1]; exact (hX i j).2
            · simp only [colNormMat]
              rw [← Finset.mul_sum, div_mul_cancel₀ _ (hp j).ne']
          have goodN : ∀ k, Good (sinkhornN A r c k) ∧ ∀ j, ∑ i, sinkhornN A r c k i j = c j := by
            intro k
            induction k with
            | zero => exact goodCol A goodA
            | succ k ih => exact goodCol _ (goodRow _ ih.1).1
          have goodM : ∀ k, Good (sinkhornM A r c k) ∧ ∀ i, ∑ j, sinkhornM A r c k i j = r i :=
            fun k => goodRow _ (goodN k).1
          have hN0 : ∀ i j, 0 ≤ N i j := by
            intro i j
            rcases (hA i j).eq_or_lt with h | h
            · rw [hN.1.1 i j h.symm]
            · exact hN.1.2 i j h
          have hM0 : ∀ i j, 0 ≤ M i j := by
            intro i j
            rcases (hA i j).eq_or_lt with h | h
            · rw [hM.1.1 i j h.symm]
            · exact hM.1.2 i j h
          have hNA : ∀ i j, 0 < N i j → 0 < A i j := by
            intro i j h
            rcases (hA i j).eq_or_lt with h' | h'
            · rw [hN.1.1 i j h'.symm] at h; exact absurd h (lt_irrefl 0)
            · exact h'
          have three : ∀ X, Good X → L N (colNormMat c X) + L (colNormMat c X) X = L N X := by
            intro X hX
            have hq : ∀ j, 0 < ∑ i, X i j := by
              intro j
              obtain ⟨i, hi⟩ := hcol j
              exact lt_of_lt_of_le ((hX i j).2.2 hi)
                (Finset.single_le_sum (fun i _ => (hX i j).1) (Finset.mem_univ i))
            have t1 : ∀ i j, colNormMat c X i j * Real.log (colNormMat c X i j / X i j)
                = colNormMat c X i j * Real.log (c j / ∑ i', X i' j) := by
              intro i j
              rcases (hX i j).1.eq_or_lt with h | h
              · simp [colNormMat, ← h]
              · rw [show colNormMat c X i j / X i j = c j / ∑ i', X i' j by
                  show c j / (∑ i', X i' j) * X i j / X i j = _
                  rw [mul_div_assoc, div_self h.ne', mul_one]]
            have t2 : ∀ i j, N i j * Real.log (N i j / X i j) - N i j * Real.log (N i j / colNormMat c X i j)
                = N i j * Real.log (c j / ∑ i', X i' j) := by
              intro i j
              rcases (hN0 i j).eq_or_lt with h | h
              · simp [← h]
              · have hx : 0 < X i j := ((hX i j).2).2 (hNA i j h)
                have hcq : 0 < c j / ∑ i', X i' j := div_pos (hc j) (hq j)
                simp only [colNormMat]
                rw [← mul_sub]; congr 1
                rw [Real.log_div h.ne' hx.ne', Real.log_div h.ne' (mul_pos hcq hx).ne',
                  Real.log_mul hcq.ne' hx.ne']; ring
            have s1 : L (colNormMat c X) X = ∑ j, c j * Real.log (c j / ∑ i', X i' j) := by
              simp only [L, t1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [← Finset.sum_mul, (goodCol X hX).2 j]
            have s2 : L N X - L N (colNormMat c X) = ∑ j, c j * Real.log (c j / ∑ i', X i' j) := by
              simp only [L, ← Finset.sum_sub_distrib, t2]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [← Finset.sum_mul, hN.2 j]
            linarith
          have four : ∀ X, Good X → (∀ j, ∑ i, X i j = c j) → (∀ i j, 0 < N i j → 0 < M i j) →
              L N (rowNormMat r X) ≤ L N X + L N M := by
            intro X hX hXc hNM
            have hp : ∀ i, 0 < ∑ j, X i j := by
              intro i
              obtain ⟨j, hj⟩ := hrow i
              exact lt_of_lt_of_le ((hX i j).2.2 hj)
                (Finset.single_le_sum (fun j _ => (hX i j).1) (Finset.mem_univ j))
            have key : ∀ i j, N i j * Real.log (N i j / rowNormMat r X i j)
                - N i j * Real.log (N i j / X i j) - N i j * Real.log (N i j / M i j)
                ≤ (∑ j', X i j') / r i * M i j - N i j := by
              intro i j
              rcases (hN0 i j).eq_or_lt with h | h
              · rw [← h]; simp only [zero_mul, sub_zero, sub_self]
                exact mul_nonneg (div_nonneg (hp i).le (hr i).le) (hM0 i j)
              · have hx := (hX i j).2.2 (hNA i j h)
                have hm := hNM i j h
                have hpi := hp i
                have hri := hr i
                have hrp : 0 < r i / ∑ j', X i j' := div_pos (hr i) (hp i)
                have ht : 0 < (∑ j', X i j') * M i j / (r i * N i j) := by positivity
                have hlog := Real.log_le_sub_one_of_pos ht
                have e : N i j * Real.log (N i j / rowNormMat r X i j)
                    - N i j * Real.log (N i j / X i j) - N i j * Real.log (N i j / M i j)
                    = N i j * Real.log ((∑ j', X i j') * M i j / (r i * N i j)) := by
                  simp only [rowNormMat]
                  rw [Real.log_div h.ne' (mul_pos hrp hx).ne', Real.log_mul hrp.ne' hx.ne',
                    Real.log_div (hr i).ne' (hp i).ne', Real.log_div h.ne' hx.ne',
                    Real.log_div h.ne' hm.ne', Real.log_div (by positivity) (by positivity),
                    Real.log_mul (hp i).ne' hm.ne', Real.log_mul (hr i).ne' h.ne']
                  ring
                rw [e]
                calc N i j * Real.log ((∑ j', X i j') * M i j / (r i * N i j))
                    ≤ N i j * (((∑ j', X i j') * M i j / (r i * N i j)) - 1) :=
                      mul_le_mul_of_nonneg_left hlog h.le
                  _ = _ := by field_simp
            have hsum : ∑ i, ∑ j, ((∑ j', X i j') / r i * M i j - N i j) = 0 := by
              have e1 : ∀ i, ∑ j, ((∑ j', X i j') / r i * M i j - N i j)
                  = (∑ j, X i j) - ∑ j, N i j := by
                intro i
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hM.2 i, div_mul_cancel₀ _ (hr i).ne']
              have a : ∑ i, ∑ j, X i j = ∑ j, c j := by
                exact Finset.sum_comm.trans (Finset.sum_congr rfl (fun j _ => hXc j))
              have b : ∑ i, ∑ j, N i j = ∑ j, c j := by
                exact Finset.sum_comm.trans (Finset.sum_congr rfl (fun j _ => hN.2 j))
              rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_sub_distrib, a, b, sub_self]
            have : L N (rowNormMat r X) - L N X - L N M ≤ 0 := by
              rw [← hsum]
              simp only [L, ← Finset.sum_sub_distrib]
              exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
            linarith
          have hposN : ∀ k i j, 0 < N i j → 0 < sinkhornN A r c k i j :=
            fun k i j h => ((goodN k).1 i j).2.2 (hNA i j h)
          have hposM : ∀ k i j, 0 < N i j → 0 < sinkhornM A r c k i j :=
            fun k i j h => ((goodM k).1 i j).2.2 (hNA i j h)
          have hposNM : ∀ k i j, 0 < sinkhornN A r c (k+1) i j → 0 < sinkhornM A r c k i j :=
            fun k i j h => ((goodM k).1 i j).2.2 ((((goodN (k+1)).1 i j).2).1 h)
          have hNs : ∀ k, sinkhornN A r c (k+1) = colNormMat c (sinkhornM A r c k) := fun k => rfl
          have hMs : ∀ k, sinkhornM A r c k = rowNormMat r (sinkhornN A r c k) := fun k => rfl
          refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
          · rw [hKL _ _ (hposN (k+1)), hKL _ _ (hposNM k), hKL _ _ (hposM k)]
            have h3 := three (sinkhornM A r c k) (goodM k).1
            rw [← hNs] at h3
            exact_mod_cast h3
          · by_cases hfin : ∀ i j, 0 < N i j → 0 < M i j
            · rw [hKL _ _ (hposM k), hKL _ _ (hposN k), hKL _ _ hfin]
              have h4 := four _ (goodN k).1 (goodN k).2 hfin
              rw [← hMs] at h4
              exact_mod_cast h4
            · push Not at hfin
              obtain ⟨i, j, h1, h2⟩ := hfin
              have hMij : M i j = 0 := le_antisymm h2 (hM0 i j)
              rw [hKLtop N M ⟨i, j, hMij, h1⟩, hKL _ _ (hposN k), EReal.coe_add_top]
              exact le_top
          · by_cases hfin : ∀ i j, 0 < N i j → 0 < M i j
            · rw [hKL _ _ (hposM k), hKL _ _ (hposNM k), hKL _ _ hfin, hKL _ _ (hposM (k+1))]
              have h3 := three (sinkhornM A r c k) (goodM k).1
              rw [← hNs] at h3
              have h4 := four _ (goodN (k+1)).1 (goodN (k+1)).2 hfin
              rw [← hMs] at h4
              have h5 : L (sinkhornN A r c (k + 1)) (sinkhornM A r c k) + L N (sinkhornM A r c (k + 1))
                  ≤ L N M + L N (sinkhornM A r c k) := by linarith
              exact_mod_cast h5
            · push Not at hfin
              obtain ⟨i, j, h1, h2⟩ := hfin
              have hMij : M i j = 0 := le_antisymm h2 (hM0 i j)
              rw [hKLtop N M ⟨i, j, hMij, h1⟩, hKL _ _ (hposM k), EReal.top_add_coe]
              exact le_top
