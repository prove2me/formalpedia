-- Prove2me | solution 1 for FoundationsML.MultiClass.erc_add_shift_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:34:56.980536+00:00
-- url     : https://prove2.me/submissions/430843c5-201e-4e5e-b9dd-42581d3c8443

import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

open FoundationsML.MultiClass

namespace ShiftERC

lemma sgn_sum_zero {m : ℕ} (i : Fin m) :
    ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) = 0 := by
  have h : ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) =
      ∑ σ : Fin m → Bool, (if (fun j => !σ j) i then (1 : ℝ) else -1) :=
    (Fintype.sum_bijective (fun σ j => !σ j)
      (Function.Involutive.bijective fun σ => funext fun j => Bool.not_not _) _ _
      fun _ => rfl).symm
  have h2 : ∀ σ : Fin m → Bool, (if (fun j => !σ j) i then (1 : ℝ) else -1) =
      -(if σ i then (1 : ℝ) else -1) := by
    intro σ; cases hσ : σ i <;> simp [hσ]
  rw [Finset.sum_congr rfl (fun σ _ => h2 σ), Finset.sum_neg_distrib] at h
  linarith

lemma shift_sum_zero {Z : Type*} {m : ℕ} (S : Fin m → Z) (c : Z → ℝ) :
    ∑ σ : Fin m → Bool, (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * c (S i)
      = 0 := by
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sgn_sum_zero, zero_mul, Finset.sum_const_zero, mul_zero]

lemma avg_abs_le {m : ℕ} (hm : 0 < m) (c : Fin m → ℝ) (M : ℝ) (h : ∀ i, |c i| ≤ M) :
    |(1 / (m : ℝ)) * ∑ i, c i| ≤ M := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / m)]
  calc 1 / (m : ℝ) * |∑ i, c i| ≤ 1 / (m : ℝ) * ∑ _i : Fin m, M := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end ShiftERC

open ShiftERC in
theorem solution {Z : Type*} {m : ℕ} (G : Set (Z → ℝ)) (hne : G.Nonempty)
    (S : Fin m → Z) (c : Z → ℝ) (hbdd : ∃ M : ℝ, ∀ g ∈ G, ∀ i, |g (S i)| ≤ M) :
    EmpiricalRademacherComplexity ((fun g : Z → ℝ => fun z => g z + c z) '' G) S
      = EmpiricalRademacherComplexity G S := by
  obtain ⟨M, hM⟩ := hbdd
  unfold EmpiricalRademacherComplexity
  congr 1
  set F : (Fin m → Bool) → (Z → ℝ) → ℝ := fun σ g =>
    (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i) with hF
  set t : (Fin m → Bool) → ℝ := fun σ =>
    (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * c (S i) with ht
  have key : ∀ σ, sSup ((F σ) '' ((fun g : Z → ℝ => fun z => g z + c z) '' G))
      = sSup ((F σ) '' G) + t σ := by
    intro σ
    have himg : (F σ) '' ((fun g : Z → ℝ => fun z => g z + c z) '' G)
        = (fun u => u + t σ) '' ((F σ) '' G) := by
      rw [Set.image_image, Set.image_image]
      apply Set.image_congr
      intro g _
      simp only [hF, ht, mul_add, Finset.sum_add_distrib]
    have hbd : BddAbove ((F σ) '' G) := by
      refine ⟨|M|, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      simp only [hF]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; simp
      · refine le_trans (le_abs_self _) (avg_abs_le hm _ |M| fun i => ?_)
        rw [abs_mul]
        have h1 : |(if σ i then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
        rw [h1, one_mul]
        exact (hM g hg i).trans (le_abs_self M)
    rw [himg]
    exact ((OrderIso.addRight (t σ)).map_csSup' (hne.image _) hbd).symm
  rw [Finset.sum_congr rfl (fun σ _ => key σ), Finset.sum_add_distrib]
  have h0 : ∑ σ : Fin m → Bool, t σ = 0 := shift_sum_zero S c
  rw [h0, add_zero]
