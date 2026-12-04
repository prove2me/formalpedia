-- Prove2me | solution 1 for TwinWidthI.FOInterp.lemma_7_13
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T12:36:35.830053+00:00
-- url     : https://prove2.me/submissions/8706dbf2-a532-494f-9545-b8e77424747f

import Definitions.hex_e7.hex_d1.Def_TwinWidthI_FOInterp_MorphismTree
import Mathlib.Data.List.Sort

open Finset TwinWidthI.FOInterp

private lemma position_le {m n : ℕ} {e : Fin m → Fin n} (he : StrictMono e) (i : Fin m) :
    i.val ≤ (e i).val := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h := ih (Nat.lt_of_succ_lt hi)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt h (he (show (⟨i, _⟩ : Fin m) < ⟨i+1, hi⟩ from Nat.lt_succ_self _)))

private lemma compress_edge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (univ : Finset V)) (ℓ : ℕ) {S T : List V}
    (e : Fin T.length → Fin S.length) (he : StrictMono e) (entry : ∀ i, T[i] = S[e i])
    {i j : Fin T.length} (h : (seqGraph G P ℓ S).Adj (e i) (e j)) :
    (seqGraph G P ℓ T).Adj i j := by
  have bound (b : Fin T.length) : ((3 ^ (ℓ - ((e b).val + 1)) : ℕ) : ℕ∞) ≤
      ((3 ^ (ℓ - (b.val + 1)) : ℕ) : ℕ∞) := by
    apply ENat.natCast_le_natCast.2
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.sub_le_sub_left (Nat.add_le_add_right (position_le he b) 1) ℓ
  rcases h with ⟨hne, h | h⟩
  · exact ⟨fun hij => hne (congrArg e hij), Or.inl ⟨he.lt_iff_lt.mp h.1, by
      rw [entry, entry]; exact h.2.trans (bound j)⟩⟩
  · exact ⟨fun hij => hne (congrArg e hij), Or.inr ⟨he.lt_iff_lt.mp h.1, by
      rw [entry, entry]; exact h.2.trans (bound i)⟩⟩

public theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (univ : Finset V)) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    prunedShuffle G P ℓ (MTX G P ℓ) = MT V ℓ := by
  classical
  apply Set.Subset.antisymm (fun _ h => h.1)
  intro S hS
  refine ⟨hS, fun k => ?_⟩
  let H := seqGraph G P ℓ S
  let L := (List.finRange S.length).filter (fun j => decide (H.Reachable j k))
  let T := L.map fun j => S[j]
  have len : T.length = L.length := List.length_map _
  have hmem (j : Fin S.length) : j ∈ L ↔ H.Reachable j k := by simp [L, List.mem_finRange]
  have sorted : L.SortedLT := ((List.sortedLT_finRange _).pairwise.filter _).sortedLT
  let e (i : Fin T.length) := L.get (i.cast len)
  have mono : StrictMono e := fun _ _ h => sorted.strictMono_get (show _ < _ from h)
  have entry (i : Fin T.length) : T[i] = S[e i] := List.getElem_map ..
  have range_e (j : Fin S.length) : (∃ i, e i = j) ↔ H.Reachable j k := by
    rw [← hmem, List.mem_iff_get]
    exact ⟨fun ⟨i, h⟩ => ⟨i.cast len, h⟩, fun ⟨i, h⟩ => ⟨i.cast len.symm, h⟩⟩
  have size : T.length ≤ S.length := by
    calc
      T.length = L.length := len
      _ ≤ (List.finRange S.length).length := List.length_filter_le ..
      _ = S.length := List.length_finRange
  change T.length ≤ ℓ ∧ (T = [] ∨ IsConnectedTuple G P ℓ T (localRoot G P ℓ S k))
  refine ⟨size.trans hS, Or.inr ⟨?_, ?_⟩⟩
  · let C := H.connectedComponentMk k
    have pre (x : C) : ∃ i, e i = x.val := (range_e _).2 (SimpleGraph.ConnectedComponent.exact x.property)
    choose rank hrank using pre
    let f : C.toSimpleGraph →g seqGraph G P ℓ T := {
      toFun := rank
      map_rel' := by
        intro x y h
        apply compress_edge G P ℓ e mono entry
        rw [hrank, hrank]
        exact h }
    apply C.connected_toSimpleGraph.map f
    intro i
    have hr := (range_e _).1 ⟨i, rfl⟩
    let x : C := ⟨e i, SimpleGraph.ConnectedComponent.sound hr⟩
    exact ⟨x, mono.injective (hrank x)⟩
  · let A := univ.filter (fun j => H.Reachable j k)
    have hA : A.Nonempty := ⟨k, by simp [A]⟩
    let r := A.min' hA
    have hr : r ∈ A := A.min'_mem hA
    obtain ⟨i, hi⟩ := (range_e r).2 (mem_filter.mp hr).2
    have pos : 0 < T.length := Nat.zero_lt_of_lt i.isLt
    let z : Fin T.length := ⟨0, pos⟩
    have hz : e z = r := le_antisymm (hi ▸ mono.monotone (show z ≤ i from Nat.zero_le _))
      (A.min'_le _ (mem_filter.mpr ⟨mem_univ _, (range_e _).1 ⟨z, rfl⟩⟩))
    refine ⟨pos, ?_⟩
    change T[z] ∈ P.part S[r]
    have first : T[z] = S[r] := (entry z).trans (congrArg S.get hz)
    rw [first]
    exact P.mem_part (mem_univ _)
