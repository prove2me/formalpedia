-- Prove2me | solution 1 for ChoresWMMS.Gamma_sup_bounds_precise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:22:41.898439+00:00
-- url     : https://prove2.me/submissions/1c34038d-2c01-4245-a4a1-a8f4e43e3282

import Theorems.hex_fa.hex_07.Thm_ChoresWMMS_theorem_4_e
import Theorems.hex_7c.hex_f3.Thm_ChoresWMMS_exists_alpha_star_wmms
import Theorems.hex_4b.hex_35.Thm_ChoresWMMS_alpha_star_twelve_digits
import Theorems.hex_4c.hex_5f.Thm_ChoresWMMS_wmms_zero_iff

open Finset ChoresWMMS

namespace ChoresWMMS.GSP

lemma cost_nonneg {N M : Type} [Fintype M] (I : Instance N M) (hI : I.Valid) (i : N) (S : Finset M) :
    0 ≤ I.cost i S := Finset.sum_nonneg (fun e _ => hI.2 i e)

lemma wmms_nonneg {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (i : N) : 0 ≤ WMMS I i := by
  obtain ⟨h1, -, -, h4⟩ := wmms_zero_iff I hI.1 i (hI.2 i)
  rcases (cost_nonneg I hI i univ).lt_or_eq with h | h
  · exact (h4 h).le
  · exact (h1.mpr h.symm).ge

/-- Feasible factors are bounded below by `0` when all shares are positive. -/
lemma feasible_nonneg {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (hμ : ∀ i, 0 < WMMS I i) (β : ℝ)
    (A : M → N) (hA : IsApproxWMMS I β A) : 0 ≤ β := by
  obtain ⟨i⟩ := (inferInstance : Nonempty N)
  have := hA i
  have hc := cost_nonneg I hI i (bundle A i)
  by_contra hb; push Not at hb
  have : β * WMMS I i < 0 := mul_neg_of_neg_of_pos hb (hμ i)
  linarith

/-- An instance with no allocation better than a positive factor has positive shares. -/
lemma pos_of_no_better {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (ρ : ℝ) (hρ : 0 < ρ)
    (hno : NoAllocationBetterThan I ρ) : ∀ i, 0 < WMMS I i := by
  intro i
  by_contra hneg
  obtain ⟨h1, -, -, h4⟩ := wmms_zero_iff I hI.1 i (hI.2 i)
  have hc0 : I.cost i univ = 0 := by
    rcases (cost_nonneg I hI i univ).lt_or_eq with h | h
    · exact absurd (h4 h) hneg
    · exact h.symm
  apply hno (fun _ => i) 0 hρ
  intro j
  by_cases hj : j = i
  · subst hj
    have : bundle (fun _ : M => j) j = univ := by ext e; simp [bundle]
    rw [this, hc0, zero_mul]
  · have : bundle (fun _ : M => i) j = ∅ := by
      ext e; simp [bundle, Ne.symm hj]
    rw [this, zero_mul]
    simp [Instance.cost]

end ChoresWMMS.GSP

open ChoresWMMS.GSP

theorem solution :
    Real.exp 1 ≤ sSup {γ : ℝ | ∃ (n m : ℕ) (_ : NeZero n) (I : Instance (Fin n) (Fin m)),
        I.Valid ∧ (∀ i, 0 < WMMS I i) ∧
        γ = sInf {β : ℝ | ∃ A : Fin m → Fin n, IsApproxWMMS I β A}} ∧
    sSup {γ : ℝ | ∃ (n m : ℕ) (_ : NeZero n) (I : Instance (Fin n) (Fin m)),
        I.Valid ∧ (∀ i, 0 < WMMS I i) ∧
        γ = sInf {β : ℝ | ∃ A : Fin m → Fin n, IsApproxWMMS I β A}} < 4.124234527129 := by
  set αs := sInf ((fun p : ℝ × ℝ => p.1 + (1 + Real.log (p.2 / p.1)) /
      ((1 + Real.log p.1) / p.1 - 1 / p.2)) '' {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2}) with hαs
  set S := {γ : ℝ | ∃ (n m : ℕ) (_ : NeZero n) (I : Instance (Fin n) (Fin m)),
        I.Valid ∧ (∀ i, 0 < WMMS I i) ∧
        γ = sInf {β : ℝ | ∃ A : Fin m → Fin n, IsApproxWMMS I β A}} with hS
  -- each γ(I) is at most α*
  have hub : ∀ γ ∈ S, γ ≤ αs := by
    rintro γ ⟨n, m, hn, I, hI, hμ, rfl⟩
    obtain ⟨A, hA⟩ := exists_alpha_star_wmms I hI
    have hbb : BddBelow {β : ℝ | ∃ A : Fin m → Fin n, IsApproxWMMS I β A} := by
      refine ⟨0, fun β hβ => ?_⟩
      obtain ⟨B, hB⟩ := hβ
      exact feasible_nonneg I hI hμ β B hB
    have hmem : αs ∈ {β : ℝ | ∃ A : Fin m → Fin n, IsApproxWMMS I β A} := ⟨A, hA⟩
    exact csInf_le hbb hmem
  -- instances of `theorem_4_e` lie in `S` with value at least `e - ε`
  have hlow : ∀ ε : ℝ, 0 < ε → ε < Real.exp 1 → ∃ γ ∈ S, Real.exp 1 - ε ≤ γ := by
    intro ε hε hεe
    obtain ⟨n, m, hn, I, hI, -, -, hno⟩ := theorem_4_e ε hε
    have hμ := pos_of_no_better I hI (Real.exp 1 - ε) (by linarith) hno
    refine ⟨sInf {β : ℝ | ∃ A : Fin m → Fin n, IsApproxWMMS I β A}, ⟨n, m, hn, I, hI, hμ, rfl⟩, ?_⟩
    obtain ⟨A, hA⟩ := exists_alpha_star_wmms I hI
    have hmem : αs ∈ {β : ℝ | ∃ A : Fin m → Fin n, IsApproxWMMS I β A} := ⟨A, hA⟩
    apply le_csInf ⟨αs, hmem⟩
    rintro β ⟨B, hB⟩
    by_contra hlt; push Not at hlt
    exact hno B β hlt hB
  have hne : S.Nonempty := by
    obtain ⟨γ, hγ, -⟩ := hlow 1 one_pos (by
      have := Real.add_one_le_exp (1 : ℝ); linarith)
    exact ⟨γ, hγ⟩
  have hbdd : BddAbove S := ⟨αs, hub⟩
  have hval := alpha_star_twelve_digits
  constructor
  · apply le_of_forall_pos_lt_add
    intro ε hε
    have he1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    obtain ⟨γ, hγ, hγe⟩ := hlow (min (ε / 2) (1 / 2)) (by positivity)
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have := le_csSup hbdd hγ
    have := min_le_left (ε / 2) (1 / 2)
    linarith
  · exact lt_of_le_of_lt (csSup_le hne hub) hval.2
