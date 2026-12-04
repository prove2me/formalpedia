-- Prove2me | solution 1 for VHC.YoungControl.graphElection_complete
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:22:12.783122+00:00
-- url     : https://prove2.me/submissions/88c63953-b663-4846-97fc-3796be680765

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection

open VHC VHC.YoungControl

private theorem logical_vertex (tests : List (List ℕ)) (bad : Bool) (u : ℕ) :
    (vertexBallot tests bad u).Perm (List.range (5+tests.length)) := by
  let ids := List.range tests.length
  let hit := fun i => (tests.getD i []).contains u
  let on := (ids.filter hit).map (5+·)
  let off := (ids.filter (fun i => !(hit i))).map (5+·)
  have perm : (on ++ off).Perm (ids.map (5+·)) := by
    simpa [on,off] using (List.filter_append_perm hit ids).map (5+·)
  rw [List.range_add, show List.range 5 = [0,1,2,3,4] from rfl]
  apply List.perm_iff_count.mpr
  intro a
  have hh := perm.count_eq a
  rw [List.count_append] at hh
  change (([2] ++ on ++ (if bad then [1,4,0] else [1,0,4]) ++ off ++ [3]).count a)
    = ([0,1,2,3,4] ++ ids.map (5+·)).count a
  cases bad <;> simp only [Bool.false_eq_true,eq_self,if_false,if_true,
    List.count_append,List.count_cons,List.count_nil] at * <;> omega

private theorem logical_support (m : ℕ) (b : Bool) :
    (supportBallot m b).Perm (List.range (5+m)) := by
  rw [List.range_add, show List.range 5 = [0,1,2,3,4] from rfl]
  apply List.perm_iff_count.mpr
  intro a
  cases b <;> simp only [supportBallot,Bool.false_eq_true,eq_self,if_false,if_true,
    List.count_append,List.count_cons,List.count_nil] <;> omega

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

private theorem block_perm (N s c : ℕ) :
    (cloneBlock N s c).Perm (cloneBlock N 0 c) := by
  by_cases hc : c < 2
  · simp [cloneBlock,hc]
  · simpa [cloneBlock,hc] using ((List.range N).rotate_perm s).map (fun i => 2+(c-2)*N+i)

private theorem flat_perm (N s : ℕ) (l : List ℕ) :
    (l.flatMap (cloneBlock N s)).Perm (l.flatMap (cloneBlock N 0)) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (block_perm N s a).append ih

private theorem clone_rank {N m s : ℕ} (hN : 0 < N) {l : List ℕ}
    (h : l.Perm (List.range m)) :
    IsRanking (((List.range m).flatMap (cloneBlock N 0)).toFinset)
      (l.flatMap (cloneBlock N s)) := by
  have hnodup : ((List.range m).flatMap (cloneBlock N 0)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨?_,?_⟩
    · intro c _
      by_cases hc : c < 2
      · simp [cloneBlock,hc]
      · simp only [cloneBlock,if_neg hc,List.rotate_zero]
        exact List.Nodup.map (fun _ _ h => Nat.add_left_cancel h) List.nodup_range
    · exact List.nodup_range.imp (fun {c d} h x hxc hxd =>
        h ((owner_block hN hxc).symm.trans (owner_block hN hxd)))
  have he := (flat_perm N s l).trans (List.Perm.flatMap_right _ h)
  exact ⟨he.nodup_iff.mpr hnodup,Finset.ext (fun a => by simpa only [List.mem_toFinset] using (he.mem_iff (a := a)))⟩

private theorem cloned_complete {m N offset : ℕ} (hN : 0<N) {B : List (List ℕ)}
    (h : ∀ b ∈ B, b.Perm (List.range m)) :
    CompleteVotes (((List.range m).flatMap (cloneBlock N 0)).toFinset)
      (cloneBallots N offset B) := by
  rintro b hb
  obtain ⟨⟨v,i⟩,hi,rfl⟩ := List.mem_map.mp hb
  have hv : v ∈ B := by
    rw [← List.zipIdx_map_fst 0 B]
    exact List.mem_map_of_mem (f := Prod.fst) hi
  exact clone_rank hN (h v hv)

theorem solution (V U : List ℕ) (E : List (ℕ × ℕ)) (k v : ℕ) :
    let (C,R,A,_,_) := graphElection V U E k v
    CompleteVotes C.toFinset (R ++ A) := by
  let tests := graphTests (V++U) E
  let f := fun u => vertexBallot tests (adjacentTo E v u) u
  let ns := 2*(V.length+U.length+1)
  let bg := supportBallot tests.length true :: List.replicate ns (supportBallot tests.length false)
  let R := bg ++ V.map f
  let N := R.length+U.length
  have hN : 0 < N := by simp [N,R,bg]
  change CompleteVotes (((List.range (5+tests.length)).flatMap (cloneBlock N 0)).toFinset)
    (cloneBallots N 0 R ++ cloneBallots N R.length (U.map f))
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · apply cloned_complete hN _ w h
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact logical_support _ _
      · have := List.eq_of_mem_replicate h
        subst b
        exact logical_support _ _
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      exact logical_vertex _ _ _
  · apply cloned_complete hN _ w h
    intro b hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb
    exact logical_vertex _ _ _
