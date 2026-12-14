-- Prove2me | solution 1 for FracTruthSched.symmetrizeGen_properties
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:28:28.763282+00:00
-- url     : https://prove2.me/submissions/8701de57-068f-4319-bf6f-9484ffd6b8e1

import Mathlib
import Definitions.hex_92.hex_24.Def_FracTruthSched_Nonneg
import Definitions.hex_7a.hex_61.Def_FracTruthSched_IsFeasibleOn
import Definitions.hex_78.hex_c2.Def_FracTruthSched_IsTruthfulOn
import Definitions.hex_91.hex_ed.Def_FracTruthSched_PaddedConstruction

set_option autoImplicit false

open FracTruthSched

namespace P2M_c06f7f27

theorem relabel_nonneg {n : ℕ} {τ : Type*} (π : Equiv.Perm τ) (s : Fin n → τ → ℝ)
    (hs : Nonneg s) : Nonneg (relabel π s) := by
  intro i j
  exact hs i (π j)

theorem relabel_update {n : ℕ} {τ : Type*} (π : Equiv.Perm τ)
    (t : Fin n → τ → ℝ) (i : Fin n) (b : τ → ℝ) :
    relabel π (Function.update t i b) = Function.update (relabel π t) i (fun e => b (π e)) := by
  funext k e
  by_cases h : k = i
  · subst h
    simp [relabel]
  · simp [relabel, Function.update_of_ne h]

theorem relabel_relabel {n : ℕ} {τ : Type*} (π γ : Equiv.Perm τ) (s : Fin n → τ → ℝ) :
    relabel π (relabel γ s) = relabel (γ * π) s := by
  funext i e
  rfl

theorem sum_perm_inv {τ : Type*} [Fintype τ] (π : Equiv.Perm τ) (w h : τ → ℝ) :
    ∑ j, w j * h (π⁻¹ j) = ∑ e, w (π e) * h e := by
  rw [← Equiv.sum_comp π]
  simp

theorem avg_form {α τ : Type*} [Fintype α] [Fintype τ] (c : ℝ) (P : α → ℝ) (X : α → τ → ℝ)
    (w : τ → ℝ) :
    c * ∑ a, P a - ∑ j, w j * (c * ∑ a, X a j) = c * ∑ a, (P a - ∑ j, w j * X a j) := by
  rw [Finset.sum_sub_distrib, mul_sub]
  congr 1
  calc ∑ j, w j * (c * ∑ a, X a j) = ∑ j, ∑ a, c * (w j * X a j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ = ∑ a, ∑ j, c * (w j * X a j) := Finset.sum_comm
    _ = c * ∑ a, ∑ j, w j * X a j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]

end P2M_c06f7f27

open P2M_c06f7f27

theorem solution {n : ℕ} {τ : Type*} [Fintype τ]
    (M : FracMech n τ) (hfeas : IsFeasibleOn Nonneg M) (htruth : IsTruthfulOn Nonneg M)
    (G : Subgroup (Equiv.Perm τ)) :
    IsFeasibleOn Nonneg (symmetrizeGen M G) ∧ IsTruthfulOn Nonneg (symmetrizeGen M G) ∧
      ∀ γ ∈ G, ∀ (s : Fin n → τ → ℝ) (i : Fin n) (e : τ),
        (symmetrizeGen M G).x (relabel γ s) i e = (symmetrizeGen M G).x s i (γ e) ∧
          (symmetrizeGen M G).P (relabel γ s) i = (symmetrizeGen M G).P s i := by
  classical
  -- the cardinality of `G` (with the instance used in `symmetrizeGen`) is positive
  have hcard : ∀ (inst : Fintype G), (0 : ℝ) < (@Fintype.card G inst : ℝ) := by
    intro inst
    have : 0 < @Fintype.card G inst := @Fintype.card_pos G inst ⟨1⟩
    exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    simp only [symmetrizeGen]
    refine ⟨?_, ?_⟩
    · intro i j
      have hc := hcard inferInstance
      constructor
      · apply mul_nonneg (by positivity)
        apply Finset.sum_nonneg
        intro π _
        exact ((hfeas _ (relabel_nonneg π.1 t ht)).1 i _).1
      · have hle : ∑ π : G, M.x (relabel π.1 t) i (π.1⁻¹ j) ≤ ∑ _π : G, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro π _
          exact ((hfeas _ (relabel_nonneg π.1 t ht)).1 i _).2
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle
        rw [one_div, inv_mul_le_iff₀ hc]
        linarith
    · intro j
      have hc := hcard inferInstance
      rw [← Finset.mul_sum, Finset.sum_comm]
      have : ∀ π : G, ∑ i, M.x (relabel π.1 t) i (π.1⁻¹ j) = 1 := fun π =>
        (hfeas _ (relabel_nonneg π.1 t ht)).2 _
      simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp
  · intro t ht i b hb
    simp only [symmetrizeGen]
    rw [avg_form, avg_form]
    have hc := hcard inferInstance
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro π _
    rw [sum_perm_inv, sum_perm_inv]
    have hnn : Nonneg (Function.update (relabel π.1 t) i (fun e => b (π.1 e))) := by
      rw [← relabel_update]
      exact relabel_nonneg _ _ hb
    have key := htruth (relabel π.1 t) (relabel_nonneg π.1 t ht) i (fun e => b (π.1 e)) hnn
    rw [← relabel_update] at key
    simpa [relabel] using key
  · intro γ hγ s i e
    simp only [symmetrizeGen]
    refine ⟨?_, ?_⟩
    · congr 1
      apply Fintype.sum_equiv (Equiv.mulLeft (⟨γ, hγ⟩ : G))
      intro π
      simp [relabel_relabel, mul_inv_rev, Equiv.Perm.mul_apply]
    · congr 1
      apply Fintype.sum_equiv (Equiv.mulLeft (⟨γ, hγ⟩ : G))
      intro π
      simp [relabel_relabel]
