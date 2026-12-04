-- Prove2me | solution 1 for DynStrings.Supplement.uniform_gap_bijection
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T20:43:54.667149+00:00
-- url     : https://prove2.me/submissions/15c5d8a1-42d6-4e09-87d7-f1e486255cb3

import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Prod

private theorem insertion_index {α : Type} [DecidableEq α] (x : α) (L : List α) (i : ℕ)
    (hx : x ∉ L) (hi : i ≤ L.length) : (L.insertIdx i x).idxOf x = i := by
  induction L generalizing i with
  | nil =>
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    simp
  | cons a L ih =>
    cases i with
    | zero => simp
    | succ i =>
      have ha : a ≠ x := fun h => hx (h ▸ List.mem_cons_self ..)
      have hL : x ∉ L := fun h => hx (List.mem_cons_of_mem _ h)
      have hi' : i ≤ L.length := Nat.le_of_succ_le_succ hi
      rw [List.insertIdx_succ_cons, List.idxOf_cons_ne _ ha, ih i hL hi']

theorem solution :
    ∀ (α : Type) [DecidableEq α] (L : List α) (x : α), L.Nodup → x ∉ L →
      let draws := L.permutations'.toFinset ×ˢ Finset.range (L.length + 1)
      draws.card = (L.length + 1).factorial ∧
      ∀ T : List α, T.Perm (x :: L) →
        (draws.filter (fun y => y.1.insertIdx y.2 x = T)).card = 1 := by
  intro α _ L x hL hx draws
  have hn : L.permutations'.Nodup :=
    (List.permutations_perm_permutations' _).nodup_iff.mp (List.nodup_permutations _ hL)
  constructor
  · dsimp [draws]
    rw [Finset.card_product, Finset.card_range, List.toFinset_card_of_nodup hn,
      ← (List.permutations_perm_permutations' L).length_eq,
      List.length_permutations, Nat.factorial_succ, Nat.mul_comm]
  · intro T hT
    have ht : T ∈ (x :: L).permutations' := List.mem_permutations'.mpr hT
    change T ∈ L.permutations'.flatMap (List.permutations'Aux x) at ht
    obtain ⟨P, hP, hPT⟩ := List.mem_flatMap.mp ht
    obtain ⟨i, hi⟩ := List.get_of_mem hPT
    have hPperm := List.mem_permutations'.mp hP
    have hit : i.1 ≤ P.length := by simpa using (Nat.le_of_lt_succ (by simpa using i.2))
    have hPi : P.insertIdx i.1 x = T := (List.get_permutations'Aux P x i.1 i.2).symm.trans hi
    have ht' : T.idxOf x = i.1 := by
      rw [← hPi]
      exact insertion_index x P _ (fun h => hx (hPperm.mem_iff.mp h)) hit
    have hset : draws.filter (fun y => y.1.insertIdx y.2 x = T) = {(P, i.1)} := by
      ext y
      simp only [draws, Finset.mem_filter, Finset.mem_product, List.mem_toFinset,
        Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hy, hj⟩, hyt⟩
        have hp := List.mem_permutations'.mp hy
        have hlen : y.2 ≤ y.1.length := hp.length_eq.symm ▸ Nat.le_of_lt_succ hj
        have hindex := insertion_index x y.1 y.2 (fun h => hx (hp.mem_iff.mp h)) hlen
        rw [hyt, ht'] at hindex
        refine Prod.ext ?_ hindex.symm
        have he : y.1.insertIdx i.1 x = P.insertIdx i.1 x := by
          simpa only [← hindex] using hyt.trans hPi.symm
        simpa only [List.eraseIdx_insertIdx_self] using congrArg (fun Q : List α => Q.eraseIdx i.1) he
      · rintro rfl
        exact ⟨⟨hP, Nat.lt_succ_of_le (hPperm.length_eq ▸ hit)⟩, hPi⟩
    rw [hset, Finset.card_singleton]
