-- Prove2me | solution 1 for Moise.eulerChar_subdivision
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T15:05:11.243892+00:00
-- url     : https://prove2.me/submissions/250fc749-1bdf-4086-bbc4-309ca2ffa502
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_2e.hex_d8.Def_Moise_Surfaces
import Mathlib.Analysis.Convex.Intrinsic
import Theorems.hex_c2.hex_2c.Thm_Moise_subdivision_cell_unique
import Theorems.hex_48.hex_f4.Thm_Moise_subdivision_open_cell_count
set_option autoImplicit false
open Moise

theorem solution {n : ℕ} (K' K : EuclideanComplex n) (hK : K.IsFinite)
    (hK' : K'.IsFinite) (h : K'.IsSubdivision K) : eulerChar K' = eulerChar K := by
  classical
  have dimle : ∀ σ : Simplex n, σ.dim < n + 1 := by
    intro σ
    have := σ.affineIndep.card_le_finrank_succ
    simp only [Fintype.card_coe] at this
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range fun v : σ.vertices => (v : EuclideanSpace ℝ (Fin n))))
    simp only [finrank_euclideanSpace, Fintype.card_fin] at h2
    unfold Simplex.dim
    have := σ.nonempty.card_pos
    omega
  set S : Finset (Simplex n) := hK.toFinset with hS
  have hSmem : ∀ σ, σ ∈ S ↔ σ ∈ K.simplices := fun σ => by rw [hS]; exact Set.Finite.mem_toFinset hK
  -- fiberwise count
  have key : ∀ d : ℕ, ({τ ∈ K'.simplices | τ.dim = d}.ncard : ℤ) =
      ∑ σ ∈ S, (({τ ∈ K'.simplices | τ.dim = d ∧
        intrinsicInterior ℝ τ.carrier ⊆ intrinsicInterior ℝ σ.carrier}.ncard : ℕ) : ℤ) := by
    intro d
    have hfin : {τ ∈ K'.simplices | τ.dim = d}.Finite := hK'.subset (fun x hx => hx.1)
    set A : Finset (Simplex n) := hfin.toFinset with hA
    let f : Simplex n → Simplex n := fun τ =>
      if hτ : τ ∈ K'.simplices then
        (Moise.subdivision_cell_unique K' K h τ hτ).choose else τ
    have hf : ∀ τ ∈ K'.simplices, f τ ∈ K.simplices ∧
        intrinsicInterior ℝ τ.carrier ⊆ intrinsicInterior ℝ (f τ).carrier := by
      intro τ hτ
      simp only [f, dif_pos hτ]
      exact (Moise.subdivision_cell_unique K' K h τ hτ).choose_spec.1
    have hfu : ∀ τ ∈ K'.simplices, ∀ σ, σ ∈ K.simplices →
        intrinsicInterior ℝ τ.carrier ⊆ intrinsicInterior ℝ σ.carrier → σ = f τ := by
      intro τ hτ σ hσ hsub
      exact (Moise.subdivision_cell_unique K' K h τ hτ).unique ⟨hσ, hsub⟩ (hf τ hτ)
    have hAmem : ∀ τ, τ ∈ A ↔ τ ∈ K'.simplices ∧ τ.dim = d := fun τ => by simp [hA]
    have hmaps : ∀ τ ∈ A, f τ ∈ S := fun τ hτ => by
      rw [hSmem]; exact (hf τ ((hAmem τ).1 hτ).1).1
    have := Finset.card_eq_sum_card_fiberwise hmaps
    have e1 : ({τ ∈ K'.simplices | τ.dim = d}.ncard) = A.card := by
      rw [← Set.ncard_coe_finset, hA, Set.Finite.coe_toFinset]
    rw [e1, this]
    push_cast
    refine Finset.sum_congr rfl (fun σ hσ => ?_)
    congr 1
    have hσK := (hSmem σ).1 hσ
    have : {τ ∈ K'.simplices | τ.dim = d ∧
        intrinsicInterior ℝ τ.carrier ⊆ intrinsicInterior ℝ σ.carrier} =
        ↑(A.filter (fun τ => f τ = σ)) := by
      ext τ
      simp only [Set.mem_setOf_eq, Finset.coe_filter, hAmem]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, (hfu τ h1 σ hσK h3).symm⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, h2, ?_⟩
        rw [← h3]; exact (hf τ h1).2
    rw [this, Set.ncard_coe_finset]
  have hfinK : ∀ d : ℕ, ({σ ∈ K.simplices | σ.dim = d}.ncard : ℤ) =
      ∑ σ ∈ S, if σ.dim = d then (1 : ℤ) else 0 := by
    intro d
    rw [Finset.sum_boole]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext σ
    simp [hSmem]
  unfold eulerChar
  simp_rw [key, hfinK, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.range (n+1))]
  refine Finset.sum_congr rfl (fun σ hσ => ?_)
  have hσK := (hSmem σ).1 hσ
  have := Moise.subdivision_open_cell_count K' K hK hK' h σ hσK
  rw [this]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, dimle σ, if_true]
