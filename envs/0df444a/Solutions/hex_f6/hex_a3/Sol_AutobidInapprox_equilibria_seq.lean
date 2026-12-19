-- Prove2me | solution 1 for AutobidInapprox.equilibria_seq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:30:18.834928+00:00
-- url     : https://prove2.me/submissions/dc237224-dfc0-49f7-87d1-e7ba8cdd6c92

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ)
    (h : ∀ t ∈ Finset.Icc 1 T, I.IsEquilibrium (m t) (x t)) :
    I.IsSecondPriceSeq T 0 m x := by
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j, max_self]
  have hprice : ∀ (mm : N → ℝ) i j, I.price mm i j = I.highestOther mm i j := fun mm i j => by
    unfold Instance.price; rw [heff]
    exact max_eq_right ((Finset.le_fold_max 0).2 (Or.inl le_rfl))
  refine ⟨hT, fun t ht => ?_, fun i => ?_⟩
  · obtain ⟨h1, h2, h3, h4, _, _⟩ := h t ht
    refine ⟨h1, h2, fun i j hp => (h3 i j hp).1, fun j => ?_⟩
    rcases (h4 j).1.lt_or_eq with hlt | heq
    · exfalso
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid (m t) i j)
        Finset.univ_nonempty
      have := ((h4 j).2 hlt i (fun i' => hi i' (Finset.mem_univ _))).1
      rw [heff] at this; exact lt_irrefl 0 this
    · exact heq
  · have hround : ∀ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j ≤
        ∑ j, x t i j * I.val i j := fun t ht => by
      have := (h t ht).2.2.2.2.1 i
      simp only [hprice] at this
      exact this
    have hsum := Finset.sum_le_sum hround
    have hTp : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hsum hTp
    linarith
