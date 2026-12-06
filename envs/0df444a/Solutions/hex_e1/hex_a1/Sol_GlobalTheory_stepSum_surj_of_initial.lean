-- Prove2me | solution 1 for GlobalTheory.stepSum_surj_of_initial
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:25:47.872086+00:00
-- url     : https://prove2.me/submissions/c1962d90-0d44-45bb-9636-1f06fba865a4

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_37.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepSumSurjectiveInitialSegment
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
open GlobalTheory
theorem solution {r : ℕ} {S : Finset (Fin r)} (hS : ∀ k ∈ S, ∀ i, i ≤ k → i ∈ S)
    (v : Fin r → ℝ) (hv : ∀ i ∉ S, v i = 0) : ∃ u, stepSum S u = v := by
  classical
  let w : ℕ → ℝ := fun n => if h : n < r then v ⟨n, h⟩ else 0
  refine ⟨fun k => w k.val - w (k.val + 1), ?_⟩
  have key : ∀ d : ℕ, ∀ i : Fin r, r - i.val = d → stepSum S (fun k => w k.val - w (k.val + 1)) i = v i := by
    intro d
    induction d with
    | zero => intro i hi; have := i.2; omega
    | succ d ih =>
      intro i hi
      unfold stepSum
      by_cases hiS : i ∈ S
      · by_cases h : i.val + 1 < r
        · set j : Fin r := ⟨i.val + 1, h⟩ with hj
          have hset : S.filter (fun k => i ≤ k) = insert i (S.filter (fun k => j ≤ k)) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_insert, Fin.le_def, hj, Fin.ext_iff]
            constructor
            · rintro ⟨hk, hik⟩
              by_cases hki : k.val = i.val
              · exact Or.inl hki
              · exact Or.inr ⟨hk, by omega⟩
            · rintro (hki | ⟨hk, hjk⟩)
              · have : k = i := Fin.ext hki
                subst this; exact ⟨hiS, le_refl _⟩
              · exact ⟨hk, by omega⟩
          have hnot : i ∉ S.filter (fun k => j ≤ k) := by
            simp [Fin.le_def, hj]
          have hj' := ih j (by simp [hj]; omega)
          unfold stepSum at hj'
          rw [hset, Finset.sum_insert hnot, hj']
          simp only [w, dif_pos i.2, dif_pos h]
          ring
        · have hset : S.filter (fun k => i ≤ k) = {i} := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_singleton, Fin.le_def]
            constructor
            · rintro ⟨hk, hik⟩; exact Fin.ext (by have := k.2; omega)
            · rintro rfl; exact ⟨hiS, le_refl _⟩
          rw [hset, Finset.sum_singleton]
          simp only [w, dif_pos i.2, dif_neg h]
          ring
      · rw [hv i hiS]
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_filter] at hk
        exact absurd (hS k hk.1 i hk.2) hiS
  funext i
  exact key _ i rfl
