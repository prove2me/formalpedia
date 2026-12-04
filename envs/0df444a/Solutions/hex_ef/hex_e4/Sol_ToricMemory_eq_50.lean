-- Prove2me | solution 1 for ToricMemory.eq_50
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:33:36.127333+00:00
-- url     : https://prove2.me/submissions/3bf0ff84-0baa-438f-a3b7-7fa2bf5fdb16

import Mathlib
import Definitions.hex_fb.hex_3e.Def_ToricMemory_Lattice
import Definitions.hex_8c.hex_a8.Def_ToricMemory_IsMLDecoder

open Finset ToricMemory

/-- Adding a cycle does not change the boundary. -/
theorem toricMemory_boundary_symmDiff_cycle {L T : ℕ} [NeZero L] [NeZero T]
    (M P : Finset (Link L T)) (hP : boundary P = ∅) :
    boundary (symmDiff M P) = boundary M := by
  ext s
  have hPs : s ∉ boundary P := by simp [hP]
  simp only [boundary, mem_filter, mem_univ, true_and] at hPs ⊢
  set f : Link L T → ℕ := fun ℓ => (if src ℓ = s then 1 else 0) + (if tgt ℓ = s then 1 else 0)
  have h1 := Finset.sum_union_inter (s₁ := M) (s₂ := P) (f := f)
  have h2 : ∑ ℓ ∈ M ∪ P, f ℓ = ∑ ℓ ∈ symmDiff M P, f ℓ + ∑ ℓ ∈ M ∩ P, f ℓ := by
    rw [symmDiff_eq_sup_sdiff_inf, sup_eq_union, inf_eq_inter,
      ← Finset.sum_sdiff (inter_subset_union : M ∩ P ⊆ M ∪ P)]
  change (∑ ℓ ∈ symmDiff M P, f ℓ) % 2 = 1 ↔ (∑ ℓ ∈ M, f ℓ) % 2 = 1
  change ¬ (∑ ℓ ∈ P, f ℓ) % 2 = 1 at hPs
  omega

/-- A chain of positive probability has every factor positive. -/
theorem toricMemory_factor_pos {L T : ℕ} [NeZero L] [NeZero T] (p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (X : Finset (Link L T)) (hX : 0 < chainProb p q X) (ℓ : Link L T) :
    0 < (if ℓ ∈ X then linkProb p q ℓ else 1 - linkProb p q ℓ) := by
  have hnn : ∀ ℓ : Link L T, 0 ≤ (if ℓ ∈ X then linkProb p q ℓ else 1 - linkProb p q ℓ) := by
    intro ℓ; unfold linkProb; split_ifs <;> linarith
  rcases (hnn ℓ).lt_or_eq with h | h
  · exact h
  · exfalso
    have : chainProb p q X = 0 := Finset.prod_eq_zero (mem_univ ℓ) h.symm
    linarith

theorem solution {L T : ℕ} [NeZero L] [NeZero T] (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (D : Finset (Site L T) → Finset (Link L T))
    (hD : IsMLDecoder p q D) (E : Finset (Link L T)) (hE : 0 < chainProb p q E)
    (P : Finset (Link L T)) (hP : boundary P = ∅) (hPE : P ⊆ symmDiff E (D (boundary E))) :
    (∏ ℓ ∈ P ∩ E, linkProb p q ℓ) * (∏ ℓ ∈ P ∩ D (boundary E), (1 - linkProb p q ℓ)) ≤
      ∏ ℓ ∈ P, Real.sqrt (linkProb p q ℓ * (1 - linkProb p q ℓ)) := by
  set M := D (boundary E) with hMdef
  obtain ⟨hbM, hmax⟩ := hD E
  set Y := symmDiff M P with hYdef
  have hY : chainProb p q Y ≤ chainProb p q M :=
    hmax Y (by rw [hYdef, toricMemory_boundary_symmDiff_cycle M P hP, hbM])
  have hMpos : 0 < chainProb p q M := lt_of_lt_of_le hE (hmax E rfl)
  set fM : Link L T → ℝ := fun ℓ => if ℓ ∈ M then linkProb p q ℓ else 1 - linkProb p q ℓ
  set R := ∏ ℓ ∈ Pᶜ, fM ℓ
  have hRpos : 0 < R := Finset.prod_pos fun ℓ _ =>
    toricMemory_factor_pos p q hp0 hp1 hq0 hq1 M hMpos ℓ
  -- P splits into P ∩ E and P ∩ M
  have hdisj : Disjoint (P ∩ E) (P ∩ M) := by
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    have := hPE (mem_inter.1 h1).1
    rw [Finset.mem_symmDiff] at this
    rcases this with ⟨_, h⟩ | ⟨_, h⟩
    · exact h (mem_inter.1 h2).2
    · exact h (mem_inter.1 h1).2
  have hunion : P = (P ∩ E) ∪ (P ∩ M) := by
    ext ℓ
    constructor
    · intro h
      have := hPE h
      rw [Finset.mem_symmDiff] at this
      rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact mem_union_left _ (mem_inter.2 ⟨h, h1⟩)
      · exact mem_union_right _ (mem_inter.2 ⟨h, h1⟩)
    · intro h
      rcases mem_union.1 h with h | h <;> exact (mem_inter.1 h).1
  have hEnM : ∀ ℓ ∈ P ∩ E, ℓ ∉ M := fun ℓ h1 h2 =>
    Finset.disjoint_left.1 hdisj h1 (mem_inter.2 ⟨(mem_inter.1 h1).1, h2⟩)
  have hsplit : ∀ f : Link L T → ℝ, ∏ ℓ ∈ P, f ℓ = (∏ ℓ ∈ P ∩ E, f ℓ) * ∏ ℓ ∈ P ∩ M, f ℓ := by
    intro f
    conv_lhs => rw [hunion]
    exact Finset.prod_union hdisj
  have hMeq : chainProb p q M = R * ((∏ ℓ ∈ P ∩ M, linkProb p q ℓ) *
      ∏ ℓ ∈ P ∩ E, (1 - linkProb p q ℓ)) := by
    rw [chainProb, ← Finset.prod_compl_mul_prod P, hsplit, mul_comm (∏ ℓ ∈ P ∩ E, _)]
    congr 2
    · exact Finset.prod_congr rfl fun ℓ h => if_pos (mem_inter.1 h).2
    · exact Finset.prod_congr rfl fun ℓ h => if_neg (hEnM ℓ h)
  have hYeq : chainProb p q Y = R * ((∏ ℓ ∈ P ∩ E, linkProb p q ℓ) *
      ∏ ℓ ∈ P ∩ M, (1 - linkProb p q ℓ)) := by
    rw [chainProb, ← Finset.prod_compl_mul_prod P, hsplit]
    congr 1
    · refine Finset.prod_congr rfl fun ℓ h => ?_
      have hn : ℓ ∉ P := Finset.mem_compl.1 h
      have : ℓ ∈ Y ↔ ℓ ∈ M := by rw [hYdef, Finset.mem_symmDiff]; tauto
      simp only [fM, this]
    · congr 1
      · refine Finset.prod_congr rfl fun ℓ h => if_pos ?_
        rw [hYdef, Finset.mem_symmDiff]; exact Or.inr ⟨(mem_inter.1 h).1, hEnM ℓ h⟩
      · refine Finset.prod_congr rfl fun ℓ h => if_neg ?_
        rw [hYdef, Finset.mem_symmDiff]; push Not
        exact ⟨fun _ => (mem_inter.1 h).1, fun _ => (mem_inter.1 h).2⟩
  rw [hMeq, hYeq] at hY
  have h49 := le_of_mul_le_mul_left hY hRpos
  have hl01 : ∀ ℓ : Link L T, 0 ≤ linkProb p q ℓ ∧ linkProb p q ℓ ≤ 1 := by
    intro ℓ; unfold linkProb; split_ifs <;> constructor <;> linarith
  have hprod : ∏ ℓ ∈ P, (linkProb p q ℓ * (1 - linkProb p q ℓ)) =
      ((∏ ℓ ∈ P ∩ E, linkProb p q ℓ) * ∏ ℓ ∈ P ∩ M, (1 - linkProb p q ℓ)) *
      ((∏ ℓ ∈ P ∩ M, linkProb p q ℓ) * ∏ ℓ ∈ P ∩ E, (1 - linkProb p q ℓ)) := by
    rw [hsplit, Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
  have hX0 : 0 ≤ (∏ ℓ ∈ P ∩ E, linkProb p q ℓ) * ∏ ℓ ∈ P ∩ M, (1 - linkProb p q ℓ) :=
    mul_nonneg (Finset.prod_nonneg fun ℓ _ => (hl01 ℓ).1)
      (Finset.prod_nonneg fun ℓ _ => by linarith [(hl01 ℓ).2])
  rw [← Real.sqrt_prod P fun ℓ _ => mul_nonneg (hl01 ℓ).1 (by linarith [(hl01 ℓ).2]),
    Real.le_sqrt hX0 (hprod ▸ mul_nonneg hX0 (le_trans hX0 h49)), hprod, sq]
  exact mul_le_mul_of_nonneg_left h49 hX0
