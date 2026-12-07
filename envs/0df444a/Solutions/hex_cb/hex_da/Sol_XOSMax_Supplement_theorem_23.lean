-- Prove2me | solution 1 for XOSMax.Supplement.theorem_23
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:53:55.608895+00:00
-- url     : https://prove2.me/submissions/64cc7d9b-1cb7-46e8-870c-d0bd99e6f2b0

import Mathlib
import Definitions.hex_f7.hex_17.Def_XOSMax_Supplement_orderClassCount

open XOSMax
open XOSMax.Supplement

/-- **Theorem 23.** The number of order-equivalence classes of additive (`1`-XOS) functions on
`[n]` is at least `2^(c n²)` for all sufficiently large `n`
(Filmus, Kawase, Kobayashi & Yamaguchi, arXiv:1811.09045v3, Theorem 23, p.14).

**Formalization Note** Additivity is the published normalized `IsKXOS 1` notion. A positive real
constant and an explicit asymptotic threshold unpack `2^Ω(n²)` without truncating its exponent. -/
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.rpow 2 (c * (n : ℝ) ^ 2) ≤ orderClassCount 1 n := by
        have bin : ∀ m k : ℕ, k < 2 ^ m → ∃ S : Finset ℕ, S ⊆ Finset.range m ∧ ∑ i ∈ S, 2 ^ i = k := by
          intro m
          induction m with
          | zero =>
            intro k hk
            refine ⟨∅, by simp, ?_⟩
            simp at hk; simp [hk]
          | succ m ih =>
            intro k hk
            by_cases h : k < 2 ^ m
            · obtain ⟨S, hS, hs⟩ := ih k h
              exact ⟨S, hS.trans (Finset.range_subset_range.mpr (Nat.le_succ m)), hs⟩
            · obtain ⟨S, hS, hs⟩ := ih (k - 2 ^ m) (by rw [pow_succ] at hk; omega)
              have hm : m ∉ S := fun h => by simpa using hS h
              refine ⟨insert m S, ?_, ?_⟩
              · intro x hx
                rw [Finset.mem_insert] at hx
                rcases hx with rfl | hx
                · simp
                · have := hS hx; simp at this ⊢; omega
              · rw [Finset.sum_insert hm, hs]; omega
        have key : ∀ n : ℕ, 2 ^ ((n / 2) * (n / 2)) ≤ orderClassCount 1 n := by
          intro n
          set m := n / 2 with hmdef
          have h2m : 2 * m ≤ n := by omega
          let kk : (Fin m → Fin (2 ^ m)) → ℕ → ℕ := fun g j => if h : j < m then (g ⟨j, h⟩).val else 0
          let w : (Fin m → Fin (2 ^ m)) → Fin n → ℝ := fun g v =>
            if v.val < m then (2 : ℝ) ^ v.val else if v.val < 2 * m then (kk g (v.val - m) : ℝ) + 1 / 2 else 0
          let F : (Fin m → Fin (2 ^ m)) → (Finset (Fin n) → Finset (Fin n) → Prop) :=
            fun g X Y => ∑ v ∈ X, w g v ≤ ∑ v ∈ Y, w g v
          have hsub : Set.range F ⊆ {R : Finset (Fin n) → Finset (Fin n) → Prop |
              ∃ f : Finset (Fin n) → ℝ, IsKXOS 1 f ∧ ∀ X Y, R X Y ↔ f X ≤ f Y} := by
            rintro _ ⟨g, rfl⟩
            refine ⟨fun X => ∑ v ∈ X, w g v, ⟨fun _ => w g, ?_⟩, fun X Y => Iff.rfl⟩
            intro X
            refine ⟨⟨0, rfl⟩, ?_⟩
            rintro _ ⟨i, rfl⟩
            exact le_refl _
          have hX : ∀ g : Fin m → Fin (2 ^ m), ∀ S : Finset ℕ, S ⊆ Finset.range m →
              ∑ v ∈ Finset.univ.filter (fun v : Fin n => v.val ∈ S), w g v = ((∑ i ∈ S, 2 ^ i : ℕ) : ℝ) := by
            intro g S hS
            rw [Finset.sum_filter]
            have : ∀ v : Fin n, (if v.val ∈ S then w g v else 0) = (fun i : ℕ => if i ∈ S then (2:ℝ) ^ i else 0) v.val := by
              intro v
              by_cases hv : v.val ∈ S
              · have := hS hv
                simp only [Finset.mem_range] at this
                simp [hv, w, this]
              · simp [hv]
            rw [Finset.sum_congr rfl (fun v _ => this v), Fin.sum_univ_eq_sum_range (fun i : ℕ => if i ∈ S then (2:ℝ) ^ i else 0) n,
              ← Finset.sum_filter]
            push_cast
            congr 1
            ext i
            simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · exact fun h => h.2
            · intro h; have := hS h; simp at this; exact ⟨by omega, h⟩
          have hb : ∀ g : Fin m → Fin (2 ^ m), ∀ j : Fin m,
              ∑ v ∈ ({⟨m + j.val, by omega⟩} : Finset (Fin n)), w g v = ((g j).val : ℝ) + 1 / 2 := by
            intro g j
            rw [Finset.sum_singleton]
            have h1 : ¬ (m + j.val < m) := by omega
            have h2 : m + j.val < 2 * m := by omega
            simp only [w, kk, h1, h2, if_false, if_true, Nat.add_sub_cancel_left, j.isLt, dif_pos]
          have hinj : Function.Injective F := by
            have half : ∀ g g' : Fin m → Fin (2 ^ m), F g = F g' → ∀ j, (g j).val ≤ (g' j).val := by
              intro g g' hgg j
              obtain ⟨S, hS, hs⟩ := bin m (g j).val (g j).isLt
              have e := congrFun (congrFun hgg (Finset.univ.filter (fun v : Fin n => v.val ∈ S)))
                ({⟨m + j.val, by omega⟩} : Finset (Fin n))
              simp only [F, hX g S hS, hX g' S hS, hb g j, hb g' j, hs] at e
              have h3 : ((g j).val : ℝ) ≤ ((g' j).val : ℝ) + 1 / 2 := e.mp (by linarith)
              have h4 : ((g j).val : ℝ) < ((g' j).val + 1 : ℕ) := by push_cast; linarith
              have := Nat.cast_lt.mp h4
              omega
            intro g g' hgg
            funext j
            exact Fin.ext (le_antisymm (half g g' hgg j) (half g' g hgg.symm j))
          have hcard : (Set.range F).ncard = 2 ^ (m * m) := by
            rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card]
            simp [Fintype.card_fin, ← pow_mul]
          rw [← hcard]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        refine ⟨1 / 16, by norm_num, 2, fun n hn => ?_⟩
        have hm : (n : ℝ) / 4 ≤ ((n / 2 : ℕ) : ℝ) := by
          have : n ≤ 4 * (n / 2) := by omega
          have : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hexp : 1 / 16 * (n : ℝ) ^ 2 ≤ ((n / 2 * (n / 2) : ℕ) : ℝ) := by
          push_cast
          have h0 : 0 ≤ (n : ℝ) / 4 := by positivity
          nlinarith
        calc Real.rpow 2 (1 / 16 * (n : ℝ) ^ 2) ≤ Real.rpow 2 ((n / 2 * (n / 2) : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = ((2 ^ (n / 2 * (n / 2)) : ℕ) : ℝ) := by
              show (2:ℝ) ^ ((n / 2 * (n / 2) : ℕ) : ℝ) = _
              rw [Real.rpow_natCast]; push_cast; ring
          _ ≤ orderClassCount 1 n := by exact_mod_cast key n
