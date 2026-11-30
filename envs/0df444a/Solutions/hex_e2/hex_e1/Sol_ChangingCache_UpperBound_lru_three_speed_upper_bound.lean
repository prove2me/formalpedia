-- Prove2me | solution 1 for ChangingCache.UpperBound.lru_three_speed_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T06:58:38.285336+00:00
-- url     : https://prove2.me/submissions/4038bdf3-5a52-4274-86d1-970fa7955b05

import Mathlib
import Definitions.hex_17.hex_8e.Def_ChangingCache_UpperBound_Model
import Theorems.hex_72.hex_be.Thm_ChangingCache_UpperBound_corollary_4_2
import Theorems.hex_6f.hex_45.Thm_ChangingCache_UpperBound_theorem_5_1

open ChangingCache.UpperBound

namespace MainAux

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- LRU commutes with injective renaming of pages. -/
theorem lruStep_map (C : ℕ → ℕ) (f : α → β) (hf : Function.Injective f) (st : LRUState α)
    (p : α) :
    lruStep C (⟨st.stack.map f, st.cache.map f, st.misses⟩ : LRUState β) (f p) =
      ⟨(lruStep C st p).stack.map f, (lruStep C st p).cache.map f, (lruStep C st p).misses⟩ := by
  unfold lruStep
  have hmem : f p ∈ st.cache.map f ↔ p ∈ st.cache := List.mem_map_of_injective hf
  by_cases h : p ∈ st.cache
  · simp [h, hmem.mpr h, List.map_erase hf]
  · have h' : f p ∉ st.cache.map f := fun h2 => h (hmem.mp h2)
    simp [h, h', List.map_erase hf, List.map_take]

theorem lruRun_map_aux (C : ℕ → ℕ) (f : α → β) (hf : Function.Injective f) (σ : List α)
    (st : LRUState α) :
    (σ.map f).foldl (lruStep C) (⟨st.stack.map f, st.cache.map f, st.misses⟩ : LRUState β) =
      ⟨(σ.foldl (lruStep C) st).stack.map f, (σ.foldl (lruStep C) st).cache.map f,
        (σ.foldl (lruStep C) st).misses⟩ := by
  induction σ generalizing st with
  | nil => rfl
  | cons p σ ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [lruStep_map C f hf st p]
    exact ih _

theorem lruRun_map_misses (C : ℕ → ℕ) (f : α → β) (hf : Function.Injective f) (σ : List α) :
    (lruRun C (σ.map f)).misses = (lruRun C σ).misses := by
  unfold lruRun
  have := lruRun_map_aux C f hf σ ⟨[], [], 0⟩
  simp only [List.map_nil] at this
  rw [this]

theorem missB_map (f : α → β) (hf : Function.Injective f) (σ : List α) (S : ℕ → Finset α)
    (T : ℕ → Finset β) (hST : ∀ i, ∀ x, f x ∈ T i ↔ x ∈ S i) (i : ℕ) :
    missB (σ.map f) T i = missB σ S i := by
  unfold missB
  rw [List.getElem?_map]
  cases σ[i]? with
  | none => rfl
  | some p => simp [hST]

theorem policyMisses_map (f : α → β) (hf : Function.Injective f) (σ : List α)
    (S : ℕ → Finset α) (T : ℕ → Finset β) (hST : ∀ i, ∀ x, f x ∈ T i ↔ x ∈ S i) (r : ℕ) :
    policyMisses (σ.map f) T r = policyMisses σ S r := by
  unfold policyMisses
  congr 1
  apply List.filter_congr
  intro x _
  exact missB_map f hf σ S T hST x

theorem optMisses_map (m : ℕ → ℕ) (f : α → β) (hf : Function.Injective f) (σ : List α) :
    optMisses m (σ.map f) = optMisses m σ := by
  unfold optMisses
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, List.length_map]
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨fun i => (T i).preimage f hf.injOn, ?_, ?_⟩
    · have hST : ∀ i, ∀ x, f x ∈ T i ↔ x ∈ (T i).preimage f hf.injOn := by
        intro i x; simp
      refine ⟨?_, ?_⟩
      · ext x; simp [hT.1]
      · intro i hi
        have hi' : i < (σ.map f).length := by simpa using hi
        obtain ⟨h1, h2⟩ := hT.2 i hi'
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [Finset.mem_preimage] at hx
          have := h1 hx
          rw [Finset.mem_insert] at this ⊢
          rcases this with h | h
          · left; apply hf; simpa using h
          · right; simpa using h
        · intro hnot
          have hnot' : (σ.map f)[i] ∉ T i := by
            simp only [List.getElem_map]
            intro hm; exact hnot (by simpa using hm)
          have := h2 hnot'
          rw [policyMisses_map f hf σ _ T hST i] at this
          have hc : ((T i).preimage f hf.injOn).card ≤ (T i).card :=
            Finset.card_le_card_of_injOn f (fun x hx => by simpa using hx) hf.injOn
          dsimp only at this ⊢
          omega
    · have hST : ∀ i, ∀ x, f x ∈ T i ↔ x ∈ (T i).preimage f hf.injOn := by
        intro i x; simp
      exact (policyMisses_map f hf σ _ T hST σ.length).symm
  · rintro ⟨S, hS, rfl⟩
    refine ⟨fun i => (S i).map ⟨f, hf⟩, ?_, ?_⟩
    · have hST : ∀ i, ∀ x, f x ∈ (S i).map ⟨f, hf⟩ ↔ x ∈ S i := by
        intro i x; simp
      refine ⟨?_, ?_⟩
      · simp [hS.1]
      · intro i hi
        have hi' : i < σ.length := by simpa using hi
        obtain ⟨h1, h2⟩ := hS.2 i hi'
        refine ⟨?_, ?_⟩
        · intro y hy
          simp only [List.getElem_map, Finset.mem_insert, Finset.mem_map,
            Function.Embedding.coeFn_mk] at hy ⊢
          obtain ⟨x, hx, rfl⟩ := hy
          rcases Finset.mem_insert.mp (h1 hx) with h | h
          · left; rw [h]
          · right; exact ⟨x, h, rfl⟩
        · intro hnot
          have hnot' : σ[i] ∉ S i := by
            intro hm; apply hnot; simp only [List.getElem_map]; exact (hST i _).mpr hm
          have := h2 hnot'
          rw [policyMisses_map f hf σ S _ hST i, Finset.card_map]
          exact this
    · have hST : ∀ i, ∀ x, f x ∈ (S i).map ⟨f, hf⟩ ↔ x ∈ S i := by
        intro i x; simp
      exact (policyMisses_map f hf σ S _ hST σ.length)

end MainAux

open MainAux in
theorem solution {α : Type*} [DecidableEq α] (m : ℕ → ℕ)
    (hm : IsMemoryProfile m) (σ : List α) :
    (lruRun (augCap 2 3 m) σ).misses ≤ 3 * optMisses m σ ∧
      ((lruRun (augCap 2 3 m) σ).misses : ℝ) / 3 ≤ (optMisses m σ : ℝ) := by
  have key : (lruRun (augCap 2 3 m) σ).misses ≤ 3 * optMisses m σ := by
    by_contra hlt
    push_neg at hlt
    set τ : List (α ⊕ ℕ) := σ.map Sum.inl with hτ
    have hL : (lruRun (augCap 2 3 m) τ).misses = (lruRun (augCap 2 3 m) σ).misses :=
      lruRun_map_misses _ Sum.inl Sum.inl_injective σ
    have hO : optMisses m τ = optMisses m σ := optMisses_map m Sum.inl Sum.inl_injective σ
    have hce : (3 : ℝ) * (optMisses m τ : ℝ) < ((lruRun (augCap 2 3 m) τ).misses : ℝ) := by
      rw [hL, hO]; exact_mod_cast hlt
    obtain ⟨m', σ', S', hred, hlt'⟩ :=
      corollary_4_2 (α := α ⊕ ℕ) 2 3 (by norm_num) m hm τ hce
    have h51 := (theorem_5_1 m' σ' S' hred).2
    have : (σ'.length : ℝ) ≤ 3 * (policyMisses σ' S' σ'.length : ℝ) := by exact_mod_cast h51
    linarith
  refine ⟨key, ?_⟩
  have : ((lruRun (augCap 2 3 m) σ).misses : ℝ) ≤ 3 * (optMisses m σ : ℝ) := by exact_mod_cast key
  linarith
