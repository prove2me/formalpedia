-- Prove2me | solution 1 for RankRobustAssort.Supplement.proposition_EC_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:32:28.508653+00:00
-- url     : https://prove2.me/submissions/9b09c201-34da-4eef-b1d1-95feb3f23a06

import Mathlib
import Definitions.hex_8b.hex_d5.Def_RankRobustAssort_InL
import Definitions.hex_d1.hex_bd.Def_RankRobustAssort_Mset
import Definitions.hex_8a.hex_33.Def_RankRobustAssort_Supplement_xi

open RankRobustAssort
open RankRobustAssort.Supplement

/-- **Proposition EC.5** (corrected: `i* ∈ S`). Let `S ∈ 𝒮` and `i ∉ S`. If there exists
`i* ∈ S` that satisfies `r_{i*} > r_i` and `ℳ_{i*} ⊆ ℳ_i`, then
`ξ_{i₁⋯i_M}(S) ≥ ξ_{i₁⋯i_M}(S ∪ {i})` for each `(i₁,…,i_M) ∈ ℒ`.

Sturt, arXiv:2112.05010v4, Proposition EC.5, p.ec54 (printed "i* ∈ 𝒮"; the proof, p.ec54,
reads "Suppose that there exists a product i* ∈ S", and the analogous Proposition 2, p.16, has
`i* ∈ S`).

Formalization Note: `S ∈ 𝒮` is `0 ∈ S`, `S ∪ {i}` is `insert i S`, `ℳ_i` is the published `Mset`,
and `ξ` takes values in `WithBot ℝ` (finite on `ℒ` for `S ∋ 0`). -/
theorem solution {n M : ℕ} (P : Problem n M) (S : Finset (Fin (n + 1))) (hS : 0 ∈ S)
    (i : Fin (n + 1)) (hi : i ∉ S)
    (hdom : ∃ i' ∈ S, P.r i < P.r i' ∧ Mset P i' ⊆ Mset P i) :
    ∀ t : Fin M → Fin (n + 1), InL P t → xi P t (insert i S) ≤ xi P t S := by
      classical
      intro t _
      obtain ⟨k, hkS, hrk, hMk⟩ := hdom
      have hki : k ≠ i := fun h => hi (h ▸ hkS)
      have hmem : ∀ m, k ∈ P.S m → i ∈ P.S m := by
        intro m hm
        have : m ∈ Mset P k := by simp [Mset, hm]
        have := hMk this
        simpa [Mset] using this
      unfold xi
      apply Finset.sup_le
      intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨hjS, σ, hσt, hσj⟩ := hj
      by_cases hji : j = i
      · subst hji
        -- construct σ'
        let f : Fin (n + 1) → ℕ := fun x => if x = k then 2 * (σ j : ℕ) + 1 else 2 * (σ x : ℕ)
        have finj : Function.Injective f := by
          intro x y hxy
          simp only [f] at hxy
          by_cases hx : x = k <;> by_cases hy : y = k
          · rw [hx, hy]
          · rw [if_pos hx, if_neg hy] at hxy; omega
          · rw [if_neg hx, if_pos hy] at hxy; omega
          · rw [if_neg hx, if_neg hy] at hxy
            have : (σ x : ℕ) = σ y := by omega
            exact σ.injective (Fin.ext this)
        let σ' : Equiv.Perm (Fin (n + 1)) := (Tuple.sort f).symm
        have hsm : StrictMono (f ∘ Tuple.sort f) :=
          (Tuple.monotone_sort f).strictMono_of_injective (finj.comp (Tuple.sort f).injective)
        have key : ∀ x y, σ' x ≤ σ' y ↔ f x ≤ f y := by
          intro x y
          have := hsm.le_iff_le (a := σ' x) (b := σ' y)
          simpa [σ'] using this.symm
        have hjtop : ∀ y ∈ S, (σ j : ℕ) < σ y := by
          intro y hy
          have h1 := hσj.2 y (Finset.mem_insert_of_mem hy)
          have h2 : σ j ≠ σ y := fun h => hi (σ.injective h ▸ hy)
          have : σ j < σ y := lt_of_le_of_ne h1 h2
          exact this
        have hk' : k ∈ S.filter (fun i => ∃ σ : Equiv.Perm (Fin (n + 1)),
            (∀ m, IsTop σ (P.S m) (t m)) ∧ IsTop σ S i) := by
          rw [Finset.mem_filter]
          refine ⟨hkS, σ', ?_, hkS, ?_⟩
          · intro m
            refine ⟨(hσt m).1, ?_⟩
            intro y hy
            have htk : t m ≠ k := by
              intro h
              have h1 := (hσt m).2 j (hmem m (h ▸ (hσt m).1))
              have h2 := hjtop k hkS
              rw [h] at h1
              have : (σ k : ℕ) ≤ σ j := h1
              omega
            rw [key]
            simp only [f, if_neg htk]
            by_cases hyk : y = k
            · rw [if_pos hyk]
              have := (hσt m).2 j (hmem m (hyk ▸ hy))
              have : (σ (t m) : ℕ) ≤ σ j := this
              omega
            · rw [if_neg hyk]
              have := (hσt m).2 y hy
              have : (σ (t m) : ℕ) ≤ σ y := this
              omega
          · intro y hy
            rw [key]
            simp only [f, if_pos rfl]
            by_cases hyk : y = k
            · rw [if_pos hyk]
            · rw [if_neg hyk]
              have := hjtop y hy
              omega
        calc ((P.r j : ℝ) : WithBot ℝ) ≤ ((P.r k : ℝ) : WithBot ℝ) := by
              exact_mod_cast hrk.le
          _ ≤ _ := Finset.le_sup (f := fun i => ((P.r i : ℝ) : WithBot ℝ)) hk'
      · have hjS' : j ∈ S := by
          rcases Finset.mem_insert.mp hjS with h | h
          · exact absurd h hji
          · exact h
        apply Finset.le_sup (f := fun i => ((P.r i : ℝ) : WithBot ℝ))
        rw [Finset.mem_filter]
        exact ⟨hjS', σ, hσt, hjS', fun y hy => hσj.2 y (Finset.mem_insert_of_mem hy)⟩
