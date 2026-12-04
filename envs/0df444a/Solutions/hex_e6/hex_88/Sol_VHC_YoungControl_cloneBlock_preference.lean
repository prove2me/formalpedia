-- Prove2me | solution 1 for VHC.YoungControl.cloneBlock_preference
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:17:59.925097+00:00
-- url     : https://prove2.me/submissions/793ba23e-e164-4cb6-9f4c-337de18b6a45

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection

open VHC VHC.YoungControl

private theorem block_position {N s c j : ℕ} (hs : s < N) (hc : 2 ≤ c) (hj : j < N) :
    let id := 2+(c-2)*N+j
    id ∈ cloneBlock N s c ∧ (cloneBlock N s c).idxOf id =
      (if s ≤ j then j-s else N-s+j) := by
  let i := if s ≤ j then j-s else N-s+j
  have hi : i < N := by dsimp [i]; split <;> omega
  have hmod : (i+s) % N = j := by
    dsimp [i]
    split
    · next h => rw [Nat.sub_add_cancel h,Nat.mod_eq_of_lt hj]
    · next h =>
        have e : N - s + j + s = j+N := by omega
        rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
  let f := fun x : ℕ => 2+(c-2)*N+x
  let B := ((List.range N).rotate s).map f
  have hB : B.Nodup := List.Nodup.map (fun x y (h : f x = f y) => Nat.add_left_cancel h)
    (List.nodup_rotate.mpr List.nodup_range)
  have hib : i < B.length := by simpa [B] using hi
  have he : B[i] = f j := by
    simp [B,List.getElem_rotate,hmod]
  have hm : f j ∈ B := he ▸ List.getElem_mem hib
  have hpos := hB.idxOf_getElem i hib
  rw [he] at hpos
  simpa only [cloneBlock,if_neg (Nat.not_lt_of_ge hc)] using And.intro hm hpos

theorem solution {N s c j : ℕ} (hN : 2 ≤ N) (hs : s < N) (hc : 2 ≤ c) (hj : j < N) :
    let id := fun i : ℕ => 2+(c-2)*N+i
    let prev := if j=0 then N-1 else j-1
    Prefers (cloneBlock N s c) (id j) (id prev) ↔ s=j := by
  dsimp only
  let prev := if j=0 then N-1 else j-1
  have hp : prev < N := by dsimp [prev]; split <;> omega
  have hjpos := block_position hs hc hj
  have hppos := block_position hs hc hp
  change Prefers _ _ (2+(c-2)*N+prev) ↔ _
  unfold Prefers
  rw [hjpos.2,hppos.2,and_iff_right hjpos.1,and_iff_right hppos.1]
  dsimp [prev]
  split_ifs <;> omega
