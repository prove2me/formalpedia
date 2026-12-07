-- Prove2me | solution 1 for SinkhornHall.Supplement.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:01:33.299915+00:00
-- url     : https://prove2.me/submissions/3ed3aec6-203d-4790-b052-18bf72c944b8

import Mathlib
import Definitions.hex_14.hex_24.Def_SinkhornHall_Model
import Definitions.hex_db.hex_e9.Def_SinkhornHall_Analysis
import Definitions.hex_b8.hex_23.Def_SinkhornHall_Supplement_KL

open Finset

open SinkhornHall
open SinkhornHall.Supplement

/-- **Lemma 2.7 (the Sinkhorn steps are the alternating minimizations of (2.7)).**
Hayashi–Hirai–Sakabe, arXiv:2204.07425v2, Lemma 2.7, p.8 (proof in Appendix A, pp.19–20):
"(1) inf_{M∈R} D(N‖M) = D(N‖R(N)) (N ∈ M).
(2) inf_{N∈C} D(N‖M) = D(C(M)‖M) (M ∈ M)."

Setting of §2 (pp.4–5, p.8): `A` is a nonnegative `n × m` matrix with neither zero rows nor
zero columns, `r`, `c` are positive vectors; `R = C` is not assumed.

**Formalization Note.** `D` is `matKL` (valued in `EReal`, `⊤` when some `M_ij = 0 < N_ij`) and the
infima are `EReal` infima over `R = rowSpace A r` and `C = colSpace A c`. The paper's `C(M)` is
defined only when every column of `M` is nonzero (p.6, division by `q_j = (M⊤1)_j`); part (2) is
stated for those `M ∈ M`. (For an `M` with a zero column every `N ∈ C` has `D(N‖M) = ∞`.) Part (1)
is stated for every `N ∈ M`: on a zero row of `N`, `rowNormMat` puts a zero row, and that row
contributes `0` to both sides. -/
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) (hcol : ∀ j, ∃ i, 0 < A i j) (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) :
    (∀ N ∈ supportSpace A,
      ⨅ M ∈ rowSpace A r, matKL N M = matKL N (rowNormMat r N)) ∧
    (∀ M ∈ supportSpace A, (∀ j, ∃ i, M i j ≠ 0) →
      ⨅ N ∈ colSpace A c, matKL N M = matKL (colNormMat c M) M) := by
        classical
        have key : ∀ x y k : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ k → (0 < x → 0 < y ∧ 0 < k) →
            x * Real.log k + (x - y * k) ≤ x * Real.log (x / y) := by
          intro x y k hx hy hk h
          rcases hx.lt_or_eq with hx | hx
          · obtain ⟨hy, hk⟩ := h hx
            have h1 := Real.log_le_sub_one_of_pos (show 0 < y * k / x by positivity)
            rw [Real.log_div (by positivity) hx.ne', Real.log_mul hy.ne' hk.ne'] at h1
            rw [Real.log_div hx.ne' hy.ne']
            have h2 := mul_le_mul_of_nonneg_left h1 hx.le
            have h3 : x * (y * k / x - 1) = y * k - x := by field_simp
            nlinarith
          · subst hx
            have : 0 ≤ y * k := mul_nonneg hy hk
            simp only [zero_mul, zero_sub, zero_div, Real.log_zero, mul_zero, zero_add]
            linarith
        have nonneg : ∀ X ∈ supportSpace A, ∀ i j, 0 ≤ X i j := by
          intro X hX i j
          rcases (hA i j).lt_or_eq with h | h
          · exact hX.2 i j h
          · exact (hX.1 i j h.symm).ge
        have klcongr : ∀ (p q q' : ι × κ → ℝ), (∀ x, p x ≠ 0 → q x = q' x) →
            SinkhornHall.klDiv p q = SinkhornHall.klDiv p q' := by
          intro p q q' h
          unfold SinkhornHall.klDiv
          have hc : (∃ x, q x = 0 ∧ 0 < p x) ↔ (∃ x, q' x = 0 ∧ 0 < p x) := by
            constructor
            · rintro ⟨x, h1, h2⟩; exact ⟨x, (h x h2.ne').symm.trans h1, h2⟩
            · rintro ⟨x, h1, h2⟩; exact ⟨x, (h x h2.ne').trans h1, h2⟩
          by_cases h1 : ∃ x, q x = 0 ∧ 0 < p x
          · rw [if_pos h1, if_pos (hc.1 h1)]
          · rw [if_neg h1, if_neg (fun h' => h1 (hc.2 h'))]
            congr 1
            apply Finset.sum_congr rfl
            intro x _
            by_cases hx : p x = 0
            · simp [hx]
            · rw [h x hx]
        refine ⟨?_, ?_⟩
        · intro N hN
          have hN0 := nonneg N hN
          set s : ι → ℝ := fun i => ∑ j, N i j with hs
          have hs0 : ∀ i, 0 ≤ s i := fun i => Finset.sum_nonneg (fun j _ => hN0 i j)
          have hspos : ∀ i j, 0 < N i j → 0 < s i := fun i j h =>
            lt_of_lt_of_le h (Finset.single_le_sum (fun j _ => hN0 i j) (Finset.mem_univ j))
          have hRdef : ∀ i j, rowNormMat r N i j = r i / s i * N i j := fun _ _ => rfl
          have hRnz : ∀ i j, 0 < N i j → 0 < rowNormMat r N i j := by
            intro i j h
            have := hspos i j h
            have := hr i
            rw [hRdef]
            positivity
          have hRterm : ∀ i j, N i j * Real.log (N i j / rowNormMat r N i j)
              = N i j * Real.log (s i / r i) := by
            intro i j
            rcases (hN0 i j).lt_or_eq with h | h
            · have h1 := hspos i j h
              have h2 := hr i
              rw [hRdef]
              congr 2
              field_simp
            · rw [← h]; simp
          have hRtop : ¬ ∃ p : ι × κ, rowNormMat r N p.1 p.2 = 0 ∧ 0 < N p.1 p.2 := by
            rintro ⟨p, h1, h2⟩; exact (hRnz _ _ h2).ne' h1
          have hRval : matKL N (rowNormMat r N)
              = ((∑ p : ι × κ, N p.1 p.2 * Real.log (s p.1 / r p.1) : ℝ) : EReal) := by
            unfold matKL SinkhornHall.klDiv
            rw [if_neg hRtop]
            congr 1
            exact Finset.sum_congr rfl (fun p _ => hRterm p.1 p.2)
          apply le_antisymm
          · set a : ι → ℝ := fun i => ∑ j, A i j with ha_def
            have ha : ∀ i, 0 < a i := by
              intro i; obtain ⟨j, hj⟩ := hrow i
              exact lt_of_lt_of_le hj (Finset.single_le_sum (fun j _ => hA i j) (Finset.mem_univ j))
            let Ms : Matrix ι κ ℝ := fun i j => if s i = 0 then r i / a i * A i j else rowNormMat r N i j
            have hMs : Ms ∈ rowSpace A r := by
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · intro i j hij
                simp only [Ms]
                split_ifs
                · rw [hij, mul_zero]
                · rw [hRdef, hN.1 i j hij, mul_zero]
              · intro i j hij
                simp only [Ms]
                split_ifs
                · have := hr i; have := ha i; positivity
                · rw [hRdef]; have := hr i; have := hs0 i; have := hN0 i j; positivity
              · intro i
                simp only [Ms]
                split_ifs with h
                · rw [← Finset.mul_sum]
                  change r i / a i * a i = r i
                  have := (ha i).ne'
                  field_simp
                · simp only [hRdef]
                  rw [← Finset.mul_sum]
                  change r i / s i * s i = r i
                  field_simp
            calc ⨅ M ∈ rowSpace A r, matKL N M ≤ matKL N Ms := iInf₂_le Ms hMs
              _ = matKL N (rowNormMat r N) := by
                unfold matKL
                apply klcongr
                intro p hp
                have : s p.1 ≠ 0 := (hspos p.1 p.2 (lt_of_le_of_ne (hN0 _ _) (Ne.symm hp))).ne'
                simp only [Ms, if_neg this]
          · apply le_iInf₂
            intro M hM
            have hM0 := nonneg M hM.1
            rw [hRval]
            unfold matKL SinkhornHall.klDiv
            split_ifs with htop
            · exact le_top
            rw [EReal.coe_le_coe_iff]
            have hz : ∑ p : ι × κ, (N p.1 p.2 - M p.1 p.2 * (s p.1 / r p.1)) = 0 := by
              rw [Fintype.sum_prod_type]
              apply Finset.sum_eq_zero
              intro i _
              dsimp only
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hM.2 i]
              change s i - r i * (s i / r i) = 0
              have := (hr i).ne'
              field_simp
              ring
            calc ∑ p : ι × κ, N p.1 p.2 * Real.log (s p.1 / r p.1)
                = ∑ p : ι × κ, N p.1 p.2 * Real.log (s p.1 / r p.1)
                  + ∑ p : ι × κ, (N p.1 p.2 - M p.1 p.2 * (s p.1 / r p.1)) := by rw [hz, add_zero]
              _ = ∑ p : ι × κ, (N p.1 p.2 * Real.log (s p.1 / r p.1)
                  + (N p.1 p.2 - M p.1 p.2 * (s p.1 / r p.1))) := by rw [Finset.sum_add_distrib]
              _ ≤ ∑ p : ι × κ, N p.1 p.2 * Real.log (N p.1 p.2 / M p.1 p.2) := by
                apply Finset.sum_le_sum
                intro p _
                apply key _ _ _ (hN0 _ _) (hM0 _ _) (div_nonneg (hs0 _) (hr _).le)
                intro h
                refine ⟨lt_of_le_of_ne (hM0 _ _) ?_, div_pos (hspos _ _ h) (hr _)⟩
                intro h'
                exact htop ⟨p, h'.symm, h⟩
        · intro M hM hMcol
          have hM0 := nonneg M hM
          set q : κ → ℝ := fun j => ∑ i, M i j with hq_def
          have hq : ∀ j, 0 < q j := by
            intro j
            obtain ⟨i, hi⟩ := hMcol j
            exact lt_of_lt_of_le (lt_of_le_of_ne (hM0 i j) (Ne.symm hi))
              (Finset.single_le_sum (fun i _ => hM0 i j) (Finset.mem_univ i))
          have hCdef : ∀ i j, colNormMat c M i j = c j / q j * M i j := fun _ _ => rfl
          have hcolsum : ∀ X ∈ colSpace A c, ∑ p : ι × κ, X p.1 p.2 * Real.log (c p.2 / q p.2)
              = ∑ j, c j * Real.log (c j / q j) := by
            intro X hX
            rw [Fintype.sum_prod_type_right]
            apply Finset.sum_congr rfl
            intro j _
            dsimp only
            rw [← Finset.sum_mul, hX.2 j]
          have hCs : colNormMat c M ∈ colSpace A c := by
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro i j hij
              rw [hCdef, hM.1 i j hij, mul_zero]
            · intro i j _
              rw [hCdef]; have := hc j; have := hq j; have := hM0 i j; positivity
            · intro j
              simp only [hCdef]
              rw [← Finset.mul_sum]
              change c j / q j * q j = c j
              have := (hq j).ne'
              field_simp
          have hCtop : ¬ ∃ p : ι × κ, M p.1 p.2 = 0 ∧ 0 < colNormMat c M p.1 p.2 := by
            rintro ⟨p, h1, h2⟩
            rw [hCdef, h1, mul_zero] at h2
            exact lt_irrefl _ h2
          have hCval : matKL (colNormMat c M) M
              = ((∑ j, c j * Real.log (c j / q j) : ℝ) : EReal) := by
            unfold matKL SinkhornHall.klDiv
            rw [if_neg hCtop, ← hcolsum _ hCs]
            congr 1
            apply Finset.sum_congr rfl
            intro p _
            dsimp only
            rcases (hM0 p.1 p.2).lt_or_eq with h | h
            · have := (hq p.2).ne'
              have := (hc p.2).ne'
              congr 2
              rw [hCdef]
              field_simp
            · rw [hCdef, ← h]; simp
          apply le_antisymm
          · exact iInf₂_le _ hCs
          · apply le_iInf₂
            intro N hN
            have hN0 := nonneg N hN.1
            rw [hCval]
            unfold matKL SinkhornHall.klDiv
            split_ifs with htop
            · exact le_top
            rw [EReal.coe_le_coe_iff]
            have hz : ∑ p : ι × κ, (N p.1 p.2 - M p.1 p.2 * (c p.2 / q p.2)) = 0 := by
              rw [Fintype.sum_prod_type_right]
              apply Finset.sum_eq_zero
              intro j _
              dsimp only
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hN.2 j]
              change c j - q j * (c j / q j) = 0
              have := (hq j).ne'
              field_simp
              ring
            calc ∑ j, c j * Real.log (c j / q j)
                = ∑ p : ι × κ, N p.1 p.2 * Real.log (c p.2 / q p.2)
                  + ∑ p : ι × κ, (N p.1 p.2 - M p.1 p.2 * (c p.2 / q p.2)) := by
                    rw [hz, add_zero, hcolsum _ hN]
              _ = ∑ p : ι × κ, (N p.1 p.2 * Real.log (c p.2 / q p.2)
                  + (N p.1 p.2 - M p.1 p.2 * (c p.2 / q p.2))) := by rw [Finset.sum_add_distrib]
              _ ≤ ∑ p : ι × κ, N p.1 p.2 * Real.log (N p.1 p.2 / M p.1 p.2) := by
                apply Finset.sum_le_sum
                intro p _
                apply key _ _ _ (hN0 _ _) (hM0 _ _) (div_nonneg (hc _).le (hq _).le)
                intro h
                refine ⟨lt_of_le_of_ne (hM0 _ _) ?_, div_pos (hc _) (hq _)⟩
                intro h'
                exact htop ⟨p, h'.symm, h⟩
