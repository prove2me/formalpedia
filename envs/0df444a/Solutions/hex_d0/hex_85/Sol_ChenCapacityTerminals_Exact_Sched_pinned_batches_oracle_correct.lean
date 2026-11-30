-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.pinned_batches_oracle_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:02:20.241375+00:00
-- url     : https://prove2.me/submissions/072778af-26e4-484e-966d-9b146df62f50

import Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction
import Theorems.hex_98.hex_c3.Thm_ChenCapacityTerminals_Exact_flowCutAnswer_optimal

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem so_contract (G : Network) (hV : G.Valid) (r : ℕ) (A : Finset ℕ) :
    let C : Finset ℕ := G.vertices \ (A ∪ {r})
    let R : Network := ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩
    R.Valid ∧ (∀ X ⊆ C, cut R X = cut G X) ∧
    (∀ X, RootSide R r X → X ⊆ C ∧ RootSide G r X) := by
  intro C R
  have hrC : r ∉ C := by simp [C]
  have hCV : C ⊆ G.vertices := sdiff_subset
  refine ⟨?_, (redirect_restriction G r C (fun _ => 0) hV hrC).1, ?_⟩
  · intro e he
    simp only [R, List.mem_map, List.mem_filter] at he
    obtain ⟨e', ⟨he', hh⟩, rfl⟩ := he
    refine ⟨?_, mem_insert_of_mem (by simpa using hh), (hV e' he').2.2⟩
    dsimp only
    split_ifs with h
    · exact mem_insert_of_mem h
    · exact mem_insert_self _ _
  · rintro X ⟨hXR, hne, hrX⟩
    have hXC : X ⊆ C := by
      intro x hx
      rcases mem_insert.1 (hXR hx) with h | h
      · exact absurd (h ▸ hx) hrX
      · exact h
    exact ⟨hXC, hXC.trans hCV, hne, hrX⟩

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices) (hn : (G.vertices.erase r).Nonempty)
    -- batches J 0, ..., J K of nonroot terminals covering every nonroot vertex
    (J : ℕ → Finset ℕ) (K : ℕ) (hJ : ∀ k, J k ⊆ G.vertices.erase r)
    (hcover : ∀ v ∈ G.vertices.erase r, ∃ k ≤ K, v ∈ J k) :
    -- before batch k, the earlier batches are pinned: contracted together with r to the root
    let A : ℕ → Finset ℕ := fun k => (range k).biUnion J
    let C : ℕ → Finset ℕ := fun k => G.vertices \ (A k ∪ {r})
    let R : ℕ → Network := fun k => ⟨insert r (C k), (G.arcs.filter (fun e => e.head ∈ C k)).map
        (fun e => ⟨if e.tail ∈ C k then e.tail else r, e.head, e.capacity⟩)⟩
    -- every unpinned terminal t of batch k gets one fixed-pair oracle query (R k, r, t)
    let cands : Finset (Finset ℕ) :=
      (range (K + 1)).biUnion fun k => (J k \ A k).image fun t => (O ⟨R k, r, t⟩).shore
    -- a cheapest reported shore exists, and every cheapest one is a rooted optimum of G
    (∃ Z ∈ cands, ∀ Y ∈ cands, cut G Z ≤ cut G Y) ∧
    ∀ Z ∈ cands, (∀ Y ∈ cands, cut G Z ≤ cut G Y) → OptimalRoot G r Z := by
  intro A C R cands
  -- each query is valid, so its shore is a minimum r-t side of R k, hence a rooted side of G
  have hq : ∀ k, ∀ t ∈ J k \ A k, OptimalPair (R k) r t (O ⟨R k, r, t⟩).shore := by
    intro k t ht
    obtain ⟨hRV, -, -⟩ := so_contract G hV r (A k)
    have htJ := hJ k (mem_sdiff.1 ht).1
    have htC : t ∈ C k := by
      refine mem_sdiff.2 ⟨mem_of_mem_erase htJ, ?_⟩
      simp only [mem_union, mem_singleton, not_or]
      exact ⟨(mem_sdiff.1 ht).2, ne_of_mem_erase htJ⟩
    have hQ : (⟨R k, r, t⟩ : ExactQuery).Valid :=
      ⟨hRV, mem_insert_self _ _, mem_insert_of_mem htC, fun h => ne_of_mem_erase htJ h.symm⟩
    exact flowCutAnswer_optimal (R k) r t _ _ (hO _ hQ).2
  have hcandside : ∀ Z ∈ cands, RootSide G r Z := by
    intro Z hZ
    simp only [cands, mem_biUnion, mem_image] at hZ
    obtain ⟨k, -, t, ht, rfl⟩ := hZ
    exact ((so_contract G hV r (A k)).2.2 _ (hq k t ht).1.1).2
  -- a rooted optimum S of G exists
  obtain ⟨S, hS, hSmin⟩ := ((G.vertices.erase r).powerset.filter (fun X => X.Nonempty)).exists_min_image
    (fun X => cut G X) (by
      obtain ⟨v, hv⟩ := hn
      exact ⟨{v}, mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 hv), singleton_nonempty v⟩⟩)
  rw [mem_filter, mem_powerset] at hS
  have hSroot : RootSide G r S :=
    ⟨hS.1.trans (erase_subset _ _), hS.2, fun h => (Finset.notMem_erase r G.vertices) (hS.1 h)⟩
  have hSopt : ∀ Y, RootSide G r Y → cut G S ≤ cut G Y := by
    intro Y hY
    refine hSmin Y (mem_filter.2 ⟨mem_powerset.2 ?_, hY.2.1⟩)
    intro y hy
    exact mem_erase.2 ⟨fun h => hY.2.2 (h ▸ hy), hY.1 hy⟩
  -- the first batch meeting S
  have hex : ∃ k, k ≤ K ∧ (J k ∩ S).Nonempty := by
    obtain ⟨v, hv⟩ := hS.2
    obtain ⟨k, hk, hvk⟩ := hcover v (hS.1 hv)
    exact ⟨k, hk, v, mem_inter.2 ⟨hvk, hv⟩⟩
  classical
  let k := Nat.find hex
  have hkK : k ≤ K := (Nat.find_spec hex).1
  obtain ⟨t, htk⟩ := (Nat.find_spec hex).2
  have hmin : ∀ j < k, Disjoint (J j) S := by
    intro j hj
    have := Nat.find_min hex hj
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra h
    exact this ⟨hj.le.trans hkK |>.trans le_rfl, Finset.nonempty_iff_ne_empty.2 h⟩
  have hAS : Disjoint (A k) S := by
    rw [Finset.disjoint_left]
    intro x hx hxS
    simp only [A, mem_biUnion, mem_range] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    exact Finset.disjoint_left.1 (hmin j hj) hxj hxS
  have htS : t ∈ S := (mem_inter.1 htk).2
  have htA : t ∈ J k \ A k := mem_sdiff.2 ⟨(mem_inter.1 htk).1, fun h => Finset.disjoint_left.1 hAS h htS⟩
  have hSC : S ⊆ C k := by
    intro x hx
    refine mem_sdiff.2 ⟨hSroot.1 hx, ?_⟩
    simp only [mem_union, mem_singleton, not_or]
    exact ⟨fun h => Finset.disjoint_left.1 hAS h hx, fun h => hSroot.2.2 (h ▸ hx)⟩
  obtain ⟨-, hcutR, hsideR⟩ := so_contract G hV r (A k)
  set X := (O ⟨R k, r, t⟩).shore with hXdef
  have hXopt := hq k t htA
  have hXC := (hsideR X hXopt.1.1).1
  have hSpair : PairSide (R k) r t S :=
    ⟨⟨hSC.trans (subset_insert _ _), hSroot.2.1, hSroot.2.2⟩, htS⟩
  have hXle : cut G X ≤ cut G S := by
    have := hXopt.2 S hSpair
    rwa [hcutR X hXC, hcutR S hSC] at this
  have hXc : X ∈ cands := by
    simp only [cands, mem_biUnion, mem_image, mem_range]
    exact ⟨k, Nat.lt_succ_of_le hkK, t, htA, rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨Z, hZ, hZmin⟩ := cands.exists_min_image (fun Y => cut G Y) ⟨X, hXc⟩
    exact ⟨Z, hZ, hZmin⟩
  · intro Z hZ hZmin
    refine ⟨hcandside Z hZ, fun Y hY => ?_⟩
    have h1 := hZmin X hXc
    have h2 := hSopt Y hY
    linarith
