-- Prove2me | solution 1 for VHC.YoungControl.clone_margin_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:22:41.796401+00:00
-- url     : https://prove2.me/submissions/0942a710-a2d5-431f-a7eb-4abb6a93b984

import Theorems.hex_e6.hex_88.Thm_VHC_YoungControl_cloneBlock_preference

open VHC VHC.YoungControl

private def owner (N x : ℕ) := if x < 2 then x else (x-2)/N+2

private theorem owner_block {N s c x : ℕ} (hN : 0 < N) (hx : x ∈ cloneBlock N s c) :
    owner N x = c := by
  by_cases hc : c < 2
  · have he : x=c := by simpa [cloneBlock,hc] using hx
    subst x
    simp [owner,hc]
  · simp only [cloneBlock,if_neg hc,List.mem_map,List.mem_rotate,List.mem_range] at hx
    obtain ⟨i,hi,rfl⟩ := hx
    unfold owner
    rw [if_neg (by omega)]
    have he : 2+(c-2)*N+i-2 = i+N*(c-2) := by rw [Nat.mul_comm N]; omega
    rw [he,Nat.add_mul_div_left _ _ hN,Nat.div_eq_of_lt hi]
    omega

private theorem prefers_left {l r : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) :
    Prefers (l++r) a b ↔ Prefers l a b := by
  simp [Prefers,ha,hb,List.idxOf_append_of_mem]

private theorem prefers_right {l r : List ℕ} {a b : ℕ} (ha : a ∉ l) (hb : b ∉ l) :
    Prefers (l++r) a b ↔ Prefers r a b := by
  simp [Prefers,ha,hb,List.idxOf_append_of_notMem]

private def cid (N c i : ℕ) := 2+(c-2)*N+i
private def predId (N j : ℕ) := if j=0 then N-1 else j-1

private theorem belongs {N s c j : ℕ} (hc : 2≤c) (hj : j<N) :
    cid N c j ∈ cloneBlock N s c := by
  simp only [cloneBlock,if_neg (Nat.not_lt_of_ge hc),List.mem_map,List.mem_rotate,List.mem_range]
  exact ⟨j,hj,rfl⟩

private theorem unique_ballot {N s c j : ℕ} (hN : 2≤N) (hs : s<N) (hc : 2≤c) (hj : j<N)
    (B : List ℕ) (h : Prefers (B.flatMap (cloneBlock N s)) (cid N c j) (cid N c (predId N j))) :
    s=j := by
  have hp : predId N j < N := by unfold predId; split <;> omega
  have ha := @belongs N s c j hc hj
  have hb := @belongs N s c (predId N j) hc hp
  induction B with
  | nil => exact False.elim (List.not_mem_nil h.1)
  | cons x xs ih =>
    by_cases he : x=c
    · subst x
      exact (cloneBlock_preference hN hs hc hj).mp ((prefers_left ha hb).mp h)
    · have pos : 0<N := by omega
      have na : cid N c j ∉ cloneBlock N s x := fun h => he ((owner_block pos h).symm.trans (owner_block pos ha))
      have nb : cid N c (predId N j) ∉ cloneBlock N s x := fun h => he ((owner_block pos h).symm.trans (owner_block pos hb))
      exact ih ((prefers_right na nb).mp h)

private theorem count_bound {N c j : ℕ} (hN : 2≤N) (hc : 2≤c) (hj : j<N)
    (B : List (List ℕ)) (offset start : ℕ) (hlen : offset+start+B.length ≤ N) :
    margin ((B.zipIdx start).map (fun bv => bv.1.flatMap (cloneBlock N (offset+bv.2))))
      (cid N c j) (cid N c (predId N j)) ≤ if offset+start ≤ j then 1 else 0 := by
  induction B generalizing start with
  | nil => simp [margin]
  | cons v B ih =>
    have hs : offset+start < N := by simp only [List.length_cons] at hlen; omega
    have ht := ih (start+1) (by simp only [List.length_cons] at hlen; omega)
    simp only [margin] at ht ⊢
    simp only [List.zipIdx_cons,List.map_cons,List.filter_cons]
    split
    · next win =>
        have eq := unique_ballot hN hs hc hj v (of_decide_eq_true win)
        simp [eq,show ¬offset+(start+1)≤j by omega] at ht ⊢
        exact ht
    · split_ifs at ht ⊢ <;> omega

theorem solution {N c j offset : ℕ} (hN : 2 ≤ N) (hc : 2 ≤ c) (hj : j < N)
    (B : List (List ℕ)) (hlen : offset+B.length ≤ N) :
    let id := fun i : ℕ => 2+(c-2)*N+i
    let prev := if j=0 then N-1 else j-1
    margin (cloneBallots N offset B) (id j) (id prev) ≤ 1 := by
  have h := count_bound hN hc hj B offset 0 (by simpa using hlen)
  exact h.trans (by split <;> decide)
