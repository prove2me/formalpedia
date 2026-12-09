-- Prove2me | solution 1 for DynBrooks.packed_tournament_mutations
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:00:16.632352+00:00
-- url     : https://prove2.me/submissions/7d873800-660a-4afe-9aa1-7071d2203d64

import Definitions.hex_84.hex_54.Def_DynBrooks_PackedTournament

open DynBrooks

private theorem path_bound (h i : ℕ) (hi : i < 2^h) : (tournamentPath i).length ≤ h := by
  induction h generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    simp [tournamentPath]
  | succ h ih =>
    by_cases hz : i = 0
    · simp [hz,tournamentPath]
    · have hq : i/2 < 2^h := by rw [pow_succ] at hi; omega
      rw [tournamentPath, dif_neg hz,List.length_cons]
      exact Nat.succ_le_succ (ih _ hq)

private theorem local_repair (n : ℕ) (keys cache : ℕ → ℕ) (i : ℕ) (hi : i ≤ n)
    (other : ∀ j, 0 < j → j ≤ n → j ≠ i → cache j = bankNodeMin n keys cache j) :
    TournamentValid n keys (refreshTournament n keys cache i) := by
  induction i using Nat.strong_induction_on generalizing cache with
  | h i ih =>
    by_cases zero : i=0
    · subst i
      simpa [refreshTournament,tournamentPath,TournamentValid] using
        (fun j hj hle => other j hj hle (by omega))
    · let c' := Function.update cache i (bankNodeMin n keys cache i)
      have unwind : refreshTournament n keys cache i = refreshTournament n keys c' (i/2) := by
        unfold refreshTournament
        rw [tournamentPath,dif_neg zero]
        rfl
      rw [unwind]
      refine ih (i/2) (by omega) c' (by omega) ?_
      intro j jpos jle jne
      have left : 2*j≠i := by omega
      have right : 2*j+1≠i := by omega
      have same : bankNodeMin n keys c' j = bankNodeMin n keys cache j := by
        simp [bankNodeMin,c',Function.update_of_ne left,Function.update_of_ne right]
      rw [same]
      by_cases ji : j=i
      · subst j
        simp [c']
      · simpa [c',Function.update_of_ne ji] using other j jpos jle ji

private theorem change_key (n : ℕ) (keys cache : ℕ → ℕ) (valid : TournamentValid n keys cache)
    (i v : ℕ) (hi : i ≤ n) :
    TournamentValid n (Function.update keys i v)
      (refreshTournament n (Function.update keys i v) cache i) := by
  apply local_repair _ _ _ _ hi
  intro j hj hle jne
  simpa [bankNodeMin,Function.update_of_ne jne] using valid j hj hle

private theorem increase (n : ℕ) (keys cache : ℕ → ℕ) (valid : TournamentValid n keys cache)
    (v : ℕ) : TournamentValid (n+1) (insertedKeys n keys v) (insertedCache n keys cache v) := by
  unfold insertedCache
  apply local_repair _ _ _ _ (by omega)
  intro j hj hle jne
  have left : 2*j ≠ n+1 := by omega
  have right : 2*j+1 ≠ n+1 := by omega
  by_cases last : j=n+1
  · subst j
    simp [bankNodeMin,insertedKeys,show ¬2*(n+1) ≤ n+1 by omega,show ¬2*(n+1)+1 ≤ n+1 by omega]
  · have cl : (2*j ≤ n+1) = (2*j ≤ n) := propext (by omega)
    have cr : (2*j+1 ≤ n+1) = (2*j+1 ≤ n) := propext (by omega)
    simpa [bankNodeMin,insertedKeys,Function.update_of_ne last,Function.update_of_ne left,
      Function.update_of_ne right,cl,cr] using valid j hj (by omega)

private theorem decrease (n : ℕ) (keys cache : ℕ → ℕ) (valid : TournamentValid n keys cache)
    (hn : 0 < n) : TournamentValid (n-1) keys (refreshTournament (n-1) keys cache (n/2)) := by
  apply local_repair _ _ _ _ (by omega)
  intro j hj hle jne
  have cl : (2*j ≤ n-1) = (2*j ≤ n) := propext (by omega)
  have cr : (2*j+1 ≤ n-1) = (2*j+1 ≤ n) := propext (by omega)
  simpa [bankNodeMin,cl,cr] using valid j hj (by omega)

private theorem comes_from (n : ℕ) (keys cache : ℕ → ℕ) (i : ℕ) :
    bankNodeMin n keys cache i = keys i ∨
    (2*i ≤ n ∧ bankNodeMin n keys cache i = cache (2*i)) ∨
    (2*i+1 ≤ n ∧ bankNodeMin n keys cache i = cache (2*i+1)) := by
  unfold bankNodeMin
  split_ifs <;> omega

private theorem attained (n : ℕ) (keys cache : ℕ → ℕ) (valid : TournamentValid n keys cache)
    (i : ℕ) (hi : 0 < i) (hle : i≤n) :
    ∃ j, i ≤ j ∧ j ≤ n ∧ cache i = keys j := by
  have eq := valid i hi hle
  rcases comes_from n keys cache i with iKey|⟨hl,el⟩|⟨hr,er⟩
  · exact ⟨i,le_rfl,hle,eq.trans iKey⟩
  · obtain ⟨j,hj,hjn,hit⟩ := attained n keys cache valid (2*i) (by omega) hl
    exact ⟨j,by omega,hjn,eq.trans (el.trans hit)⟩
  · obtain ⟨j,hj,hjn,hit⟩ := attained n keys cache valid (2*i+1) (by omega) hr
    exact ⟨j,by omega,hjn,eq.trans (er.trans hit)⟩
termination_by n-i
decreasing_by all_goals omega

private theorem root_smaller (n : ℕ) (keys cache : ℕ → ℕ) (valid : TournamentValid n keys cache)
    (i : ℕ) (hi : 0 < i) (hle : i ≤ n) : cache 1 ≤ cache i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases first : i=1
    · simp [first]
    let p := i/2
    have pp : 0 < p := by dsimp [p]; omega
    have pl : p < i := by dsimp [p]; omega
    refine (ih p pl pp (by omega)).trans ?_
    rw [valid p pp (by omega),bankNodeMin]
    by_cases lc : 2*p=i
    · rw [lc,if_pos hle]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · have rc : 2*p+1=i := by dsimp [p] at *; omega
      rw [rc,if_pos hle]
      exact (min_le_right _ _).trans (min_le_right _ _)

private theorem root_minimum (n : ℕ) (keys cache : ℕ → ℕ) (valid : TournamentValid n keys cache)
    (hn : 0 < n) : cache 1 ∈ denseKeys n keys ∧ ∀ k ∈ denseKeys n keys, cache 1 ≤ k := by
  obtain ⟨i,lo,hi,atKey⟩ := attained n keys cache valid 1 (by decide) hn
  refine ⟨Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr ⟨lo,hi⟩,atKey.symm⟩,?_⟩
  intro k hk
  obtain ⟨j,mem,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp mem
  have edge : cache j ≤ keys j := (valid j lo hi).le.trans (min_le_left _ _)
  exact (root_smaller n keys cache valid j lo hi).trans edge

private theorem insert_set (n : ℕ) (keys : ℕ → ℕ) (v : ℕ) :
    denseKeys (n+1) (insertedKeys n keys v) = insert v (denseKeys n keys) := by
  ext k
  constructor
  · intro hk
    obtain ⟨j,range,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp range
    by_cases newKey : j=n+1
    · simp [newKey,insertedKeys]
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨lo,by omega⟩,
        by simp [insertedKeys,Function.update_of_ne newKey]⟩
  · intro hk
    rcases Finset.mem_insert.mp hk with rfl|prior
    · exact Finset.mem_image.mpr ⟨n+1,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,
        by simp [insertedKeys]⟩
    · obtain ⟨j,range,rfl⟩ := Finset.mem_image.mp prior
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp range
      exact Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨lo,by omega⟩,
        by simp [insertedKeys,Function.update_of_ne (by omega : j≠n+1)]⟩

private theorem erased_set (n : ℕ) (keys : ℕ → ℕ) (i : ℕ) (hpos : 0 < i) (hi : i≤n)
    (injective : Set.InjOn keys (Set.Icc 1 n)) :
    denseKeys (n-1) (erasedKeys n keys i) = (denseKeys n keys).erase (keys i) := by
  have iin : i ∈ Set.Icc 1 n := ⟨hpos,hi⟩
  have nin : n ∈ Set.Icc 1 n := ⟨by omega,le_rfl⟩
  ext k
  constructor
  · intro hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨lo,le⟩ := Finset.mem_Icc.mp hj
    have mem : j ∈ Set.Icc 1 n := ⟨lo,by omega⟩
    by_cases chosen : j=i
    · subst j
      have small : i < n := by omega
      simp only [erasedKeys,if_pos small,Function.update_self]
      exact Finset.mem_erase.mpr ⟨fun he => (by omega : n≠i) (injective nin iin he),
        Finset.mem_image.mpr ⟨n,Finset.mem_Icc.mpr nin,rfl⟩⟩
    · have he : erasedKeys n keys i j = keys j := by
        unfold erasedKeys
        split <;> simp [Function.update_of_ne chosen]
      rw [he]
      exact Finset.mem_erase.mpr ⟨fun he => chosen (injective mem iin he),
        Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr mem,rfl⟩⟩
  · intro hk
    obtain ⟨notDeleted,prior⟩ := Finset.mem_erase.mp hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp prior
    obtain ⟨lo,le⟩ := Finset.mem_Icc.mp hj
    have different : j≠i := fun he => notDeleted (congrArg keys he)
    by_cases last : j=n
    · subst j
      have small : i < n := by omega
      exact Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr ⟨hpos,by omega⟩,
        by simp [erasedKeys,small]⟩
    · refine Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨lo,by omega⟩,?_⟩
      unfold erasedKeys
      split <;> simp [Function.update_of_ne different]

theorem solution :
    (∀ i, (tournamentPath i).length ≤ Nat.clog 2 (i+2)) ∧
    ∀ n (keys cache : ℕ → ℕ), TournamentValid n keys cache →
      (0 < n → cache 1 ∈ denseKeys n keys ∧ ∀ k ∈ denseKeys n keys, cache 1 ≤ k) ∧
      (∀ v, TournamentValid (n+1) (insertedKeys n keys v) (insertedCache n keys cache v) ∧
        denseKeys (n+1) (insertedKeys n keys v) = insert v (denseKeys n keys)) ∧
      (∀ i, 0 < i → i ≤ n → Set.InjOn keys (Set.Icc 1 n) →
        TournamentValid (n-1) (erasedKeys n keys i) (erasedCache n keys cache i) ∧
          denseKeys (n-1) (erasedKeys n keys i) = (denseKeys n keys).erase (keys i)) := by

  refine ⟨?_,?_⟩
  · intro i
    have cap := Nat.le_pow_clog (by decide : 1 < 2) (i+2)
    exact path_bound _ i (by omega)
  · intro n keys cache valid
    refine ⟨root_minimum n keys cache valid,fun v => ⟨increase n keys cache valid v,insert_set n keys v⟩,?_⟩
    intro i pos hi unique
    refine ⟨?_,erased_set n keys i pos hi unique⟩
    have smaller := decrease n keys cache valid (by omega)
    by_cases replace : i < n
    · simpa [erasedCache,erasedKeys,replace] using
        change_key (n-1) keys _ smaller i (keys n) (by omega)
    · simpa [erasedKeys,erasedCache,replace] using smaller
