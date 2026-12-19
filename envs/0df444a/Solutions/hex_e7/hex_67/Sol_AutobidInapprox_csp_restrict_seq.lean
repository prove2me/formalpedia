-- Prove2me | solution 1 for AutobidInapprox.csp_restrict_seq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:40:30.253502+00:00
-- url     : https://prove2.me/submissions/e48fdf04-b577-4e38-8225-47810815ec8b

import Mathlib
import Definitions.hex_6f.hex_f3.Def_AutobidInapprox_CspInstance
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

namespace CRS

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (by simp at hi'; exact hi')⟩

theorem bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', by simp [h], le_rfl⟩)

theorem ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

variable (d : ℕ) (L ι : Type) [Fintype L] [Fintype ι] (cl : ι → Finset (Fin d × L))
  (η M K ε : ℝ)

theorem v_ll (p : Fin d × L) (q : Fin d × Option L) :
    (cspInstance d L ι cl η M K ε).val (Sum.inl p) (Sum.inl q) = (labelGadgets d L η M K).val p q :=
  rfl

theorem v_rl (c : ι) (q : Fin d × Option L) :
    (cspInstance d L ι cl η M K ε).val (Sum.inr c) (Sum.inl q) = 0 := rfl

theorem v_lr (p : Fin d × L) (c : ι) :
    (cspInstance d L ι cl η M K ε).val (Sum.inl p) (Sum.inr c) = if p ∈ cl c then 1 / M else 0 :=
  rfl

theorem v_rr (c c' : ι) :
    (cspInstance d L ι cl η M K ε).val (Sum.inr c) (Sum.inr c') = if c = c' then 1 + ε else 0 := rfl

theorem lg_val_le (hη : 0 ≤ η) (hK : 0 ≤ K) (hM : 1 ≤ M) (p : Fin d × L) (q : Fin d × Option L) :
    0 ≤ (labelGadgets d L η M K).val p q := by
  simp only [labelGadgets, labelGadget]
  split_ifs
  · cases q.2 with
    | none => simp; positivity
    | some τ => simp only [Option.elim]; split_ifs <;> nlinarith
  · exact le_rfl

/-- Some label values every gadget item positively. -/
theorem witness [Nonempty L] (hη : 0 < η) (hK : 0 < K) (hM : 1 ≤ M) (q : Fin d × Option L) :
    ∃ p, 0 < (labelGadgets d L η M K).val p q := by
  obtain ⟨i, j⟩ := q
  cases j with
  | none =>
    obtain ⟨σ⟩ := ‹Nonempty L›
    exact ⟨(i, σ), by simp [labelGadgets, labelGadget]; positivity⟩
  | some σ =>
    exact ⟨(i, σ), by simp [labelGadgets, labelGadget]; nlinarith⟩

theorem ho_restrict (hη : 0 ≤ η) (hK : 0 ≤ K) (hM : 1 ≤ M) (m : (Fin d × L) ⊕ ι → ℝ)
    (p : Fin d × L) (q : Fin d × Option L) :
    (cspInstance d L ι cl η M K ε).highestOther m (Sum.inl p) (Sum.inl q) =
      (labelGadgets d L η M K).highestOther (fun p => m (Sum.inl p)) p q := by
  apply le_antisymm
  · apply ho_le _ _ _ _ (ho_nonneg _ _ _ _)
    rintro (p' | c) hne
    · have hp : p' ≠ p := fun h => hne (by rw [h])
      have := bid_le_ho (labelGadgets d L η M K) (fun p => m (Sum.inl p)) hp q
      simpa [Instance.bid, v_ll] using this
    · simp only [Instance.bid, v_rl, mul_zero]
      exact ho_nonneg _ _ _ _
  · apply ho_le _ _ _ _ (ho_nonneg _ _ _ _)
    intro p' hp
    have hne : (Sum.inl p' : (Fin d × L) ⊕ ι) ≠ Sum.inl p := fun h => hp (Sum.inl_injective h)
    have := bid_le_ho (cspInstance d L ι cl η M K ε) m hne (Sum.inl q)
    simpa [Instance.bid, v_ll] using this

end CRS

open CRS in
theorem solution (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε β : ℝ) (hη : 0 < η) (hK : 0 < K) (hM : 1 ≤ M)
    (hε : 0 < ε) (T : ℕ) (m : ℕ → (Fin d × L) ⊕ ι → ℝ)
    (x : ℕ → (Fin d × L) ⊕ ι → (Fin d × Option L) ⊕ ι → ℝ)
    (hseq : (cspInstance d L ι cl η M K ε).IsSecondPriceSeq T β m x) :
    (∀ t ∈ Finset.Icc 1 T, ∀ c q, x t (Sum.inr c) (Sum.inl q) = 0) ∧
    (∀ t ∈ Finset.Icc 1 T, ∀ p c, x t (Sum.inl p) (Sum.inr c) = 0) ∧
    (labelGadgets d L η M K).IsSecondPriceSeq T β (fun t p => m t (Sum.inl p))
      (fun t p q => x t (Sum.inl p) (Sum.inl q)) := by
  obtain ⟨hT, hauc, hros⟩ := hseq
  have hM0 : 0 < M := by linarith
  -- clause autobidders never receive gadget items
  have hz1 : ∀ t ∈ Finset.Icc 1 T, ∀ c q, x t (Sum.inr c) (Sum.inl q) = 0 := by
    intro t ht c q
    obtain ⟨hm, hx, htop, _⟩ := hauc t ht
    by_contra hne
    have hpos : 0 < x t (Sum.inr c) (Sum.inl q) := lt_of_le_of_ne (hx _ _).1 (Ne.symm hne)
    obtain ⟨p, hp⟩ := witness d L η M K hη hK hM q
    have h1 := htop _ _ hpos (Sum.inl p)
    simp only [Instance.bid, v_rl, mul_zero, v_ll] at h1
    have := (hm (Sum.inl p)).1
    nlinarith
  -- label autobidders never receive clause items
  have hz2 : ∀ t ∈ Finset.Icc 1 T, ∀ p c, x t (Sum.inl p) (Sum.inr c) = 0 := by
    intro t ht p c
    obtain ⟨hm, hx, htop, _⟩ := hauc t ht
    by_contra hne
    have hpos : 0 < x t (Sum.inl p) (Sum.inr c) := lt_of_le_of_ne (hx _ _).1 (Ne.symm hne)
    have h1 := htop _ _ hpos (Sum.inr c)
    simp only [Instance.bid, v_lr, v_rr, if_true] at h1
    have hmc := (hm (Sum.inr c)).1
    have hmp := (hm (Sum.inl p)).2
    have hle : m t (Sum.inl p) * (if p ∈ cl c then 1 / M else 0) ≤ 1 := by
      split_ifs
      · calc m t (Sum.inl p) * (1 / M) ≤ M * (1 / M) :=
              mul_le_mul_of_nonneg_right hmp (by positivity)
          _ = 1 := by field_simp
      · simp
    have : (cspInstance d L ι cl η M K ε).M = M := rfl
    nlinarith
  refine ⟨hz1, hz2, hT, fun t ht => ?_, fun p => ?_⟩
  · obtain ⟨hm, hx, htop, hcol⟩ := hauc t ht
    refine ⟨fun p => hm (Sum.inl p), fun p q => hx _ _, fun p q hpos p' => ?_, fun q => ?_⟩
    · have := htop _ _ hpos (Sum.inl p')
      simpa [Instance.bid, v_ll] using this
    · have := hcol (Sum.inl q)
      rw [Fintype.sum_sum_type] at this
      rw [Finset.sum_eq_zero (fun c _ => hz1 t ht c q), add_zero] at this
      exact this
  · have h := hros (Sum.inl p)
    have hv : ∀ t ∈ Finset.Icc 1 T,
        ∑ j, x t (Sum.inl p) j * (cspInstance d L ι cl η M K ε).val (Sum.inl p) j =
          ∑ q, x t (Sum.inl p) (Sum.inl q) * (labelGadgets d L η M K).val p q := by
      intro t ht
      simp only [Fintype.sum_sum_type, hz2 t ht p, zero_mul, Finset.sum_const_zero, add_zero]
      rfl
    have hp : ∀ t ∈ Finset.Icc 1 T,
        ∑ j, x t (Sum.inl p) j * (cspInstance d L ι cl η M K ε).highestOther (m t) (Sum.inl p) j =
          ∑ q, x t (Sum.inl p) (Sum.inl q) *
            (labelGadgets d L η M K).highestOther (fun p => m t (Sum.inl p)) p q := by
      intro t ht
      simp only [Fintype.sum_sum_type, hz2 t ht p, zero_mul, Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr rfl (fun q _ => by
        rw [ho_restrict d L ι cl η M K ε hη.le hK.le hM])
    rw [Finset.sum_congr rfl hv, Finset.sum_congr rfl hp] at h
    exact h
