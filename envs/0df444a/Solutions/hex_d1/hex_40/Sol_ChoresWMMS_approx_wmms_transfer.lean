-- Prove2me | solution 1 for ChoresWMMS.approx_wmms_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:02:19.909418+00:00
-- url     : https://prove2.me/submissions/04d620cb-a76a-4409-9826-9e5c2ad331cf

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution {N M M' : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] [Fintype M'] [DecidableEq M'] (I : ChoresWMMS.Instance N M)
    (I' : ChoresWMMS.Instance N M') (f : M → M') (hf : Function.Injective f)
    (hv : ∀ i e, I.v i e ≤ I'.v i (f e)) (hnn : ∀ i e', 0 ≤ I'.v i e')
    (α c : ℝ) (hα : 0 ≤ α) (hW : ∀ i, WMMS I' i ≤ c * WMMS I i)
    (A' : M' → N) (hA : IsApproxWMMS I' α A') :
    IsApproxWMMS I (α * c) (A' ∘ f) := by
  intro i
  have hcost : I.cost i (bundle (A' ∘ f) i) ≤ I'.cost i (bundle A' i) := by
    unfold Instance.cost
    calc ∑ e ∈ bundle (A' ∘ f) i, I.v i e ≤ ∑ e ∈ bundle (A' ∘ f) i, I'.v i (f e) :=
          Finset.sum_le_sum (fun e _ => hv i e)
      _ = ∑ e' ∈ (bundle (A' ∘ f) i).map ⟨f, hf⟩, I'.v i e' := by rw [Finset.sum_map]; rfl
      _ ≤ ∑ e' ∈ bundle A' i, I'.v i e' := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro e' he'
            simp only [Finset.mem_map, bundle, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, Function.comp] at he' ⊢
            obtain ⟨e, he, rfl⟩ := he'
            exact he
          · intro e' _ _; exact hnn i e'
  calc I.cost i (bundle (A' ∘ f) i) ≤ I'.cost i (bundle A' i) := hcost
    _ ≤ α * WMMS I' i := hA i
    _ ≤ α * (c * WMMS I i) := mul_le_mul_of_nonneg_left (hW i) hα
    _ = α * c * WMMS I i := by ring
