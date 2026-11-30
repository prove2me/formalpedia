-- Prove2me | solution 1 for three_point_affine_repair_is_a_perfect_matching
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:29:22.681236+00:00
-- url     : https://prove2.me/submissions/c10a8f6d-d826-47fe-9f34-f47e6b2f5995

import Definitions.hex_8d.hex_e0.Def_B66P0303
import Mathlib.Tactic.FinCases

set_option maxRecDepth 16384
set_option maxHeartbeats 0

open P0303

private theorem tripleMem (l : List Nat) (a x y z : Nat) :
    (x,y,z)∈triplesFrom l a ↔ x=a ∧ y∈l ∧ z∈l ∧ x<y ∧ y<z := by
  simp only [triplesFrom,List.mem_flatMap,List.mem_filter,List.mem_map,Prod.mk.injEq,decide_eq_true_eq]
  constructor
  · rintro ⟨b,⟨hb,hab⟩,c,⟨hc,hbc⟩,rfl,rfl,rfl⟩
    exact ⟨rfl,hb,hc,hab,hbc⟩
  · rintro ⟨rfl,hy,hz,hxy,hyz⟩
    exact ⟨y,⟨hy,hxy⟩,z,⟨hz,hyz⟩,rfl,rfl,rfl⟩

private theorem memOutside (a : Nat) : a∈outside ↔ 16≤a ∧ a<64 := by
  simp only [outside,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨t,ht,rfl⟩; omega
  · intro h; exact ⟨a-16,by omega,by omega⟩

private theorem memThird (a : Nat) : a∈thirds ↔ 48≤a ∧ a<64 := by
  simp only [thirds,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨t,ht,rfl⟩; omega
  · intro h; exact ⟨a-48,by omega,by omega⟩

private theorem classified (a : Fin 48) : classificationSlice (a.val+16) = true := by
  fin_cases a <;> decide +kernel

private theorem repairMatch (x y z : Nat) (hx : x∈outside) (hy : y∈outside) (hz : z∈outside)
    (xy : x<y) (yz : y<z) : repairs (x,y,z) = perfectMatching (x,y,z) := by
  have ⟨hlo,hhi⟩ := (memOutside x).mp hx
  let a : Fin 48 := ⟨x-16,by omega⟩
  have eq : a.val+16=x := by dsimp [a]; omega
  have h := classified a
  rw [eq] at h
  have hm := List.all_eq_true.mp h (x,y,z) ((tripleMem _ _ _ _ _).mpr ⟨rfl,hy,hz,xy,yz⟩)
  exact (beq_iff_eq.mp hm)

private theorem sameLayer {x y : Nat} (h : edgeBit (x^^^y) ≠ 0) : x/16=y/16 := by
  have hr : x^^^y<16 := Nat.lt_of_not_ge (fun zl => h (by simp [edgeBit,zl]))
  have he : (x/16)^^^(y/16)=0 := by
    rw [show (x/16)^^^(y/16)=(x^^^y)/16 from (Nat.xor_div_two_pow (n:=4)).symm]
    exact Nat.div_eq_of_lt hr
  have hh := congrArg (·^^^(y/16)) he
  simpa [Nat.xor_assoc] using hh

private theorem slots (d a b c x : Nat) (hd : d≤15) (ha : a∈thirds) (hb : b∈thirds) (hc : c∈thirds)
    (hx : x ∈ shell d (a,b,c)) :
    (x/16=1 ∧ (x=16 ∨ x=16+d)) ∨ (x/16=2 ∧ (x=32 ∨ x=32+d)) ∨
      (x/16=3 ∧ (x=a ∨ x=b ∨ x=c)) := by
  obtain ⟨am,aM⟩ := (memThird a).mp ha
  obtain ⟨bm,bM⟩ := (memThird b).mp hb
  obtain ⟨cm,cM⟩ := (memThird c).mp hc
  simp only [shell,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem shellIff (d a b c : Nat) (hd : d≤15) (hab : a<b) (hbc : b<c)
    (ha : a∈thirds) (hb : b∈thirds) (hc : c∈thirds) :
    actualShellRepair d (a,b,c) = perfectMatching (a,b,c) := by
  let l := shell d (a,b,c)
  have abc (x : Nat) (hx : x∈l) := slots d a b c x hd ha hb hc hx
  have out (x : Nat) (hx : x∈l) : x∈outside := by
    rw [memOutside]
    rcases abc x hx with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> omega
  have selected : (a,b,c)∈l.flatMap (triplesFrom l) := by
    apply List.mem_flatMap.mpr
    have mm : a∈l ∧ b∈l ∧ c∈l := by simp [l,shell]
    exact ⟨a,mm.1,(tripleMem _ _ _ _ _).mpr ⟨rfl,mm.2.1,mm.2.2,hab,hbc⟩⟩
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨⟨x,y,z⟩,ht,hr⟩ := List.any_eq_true.mp h
    obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp ht
    obtain ⟨rfl,hy,hz,xy,yz⟩ := (tripleMem _ _ _ _ _).mp hm
    rw [repairMatch x y z (out x hv) (out y hy) (out z hz) xy yz] at hr
    have hn : edgeBit (x^^^y)≠0 ∧ edgeBit (x^^^z)≠0 := by
      simp only [perfectMatching,Bool.and_eq_true,decide_eq_true_eq] at hr
      exact ⟨hr.1.1.1.1.1,hr.1.1.1.1.2⟩
    have hxy := sameLayer hn.1
    have hxz := sameLayer hn.2
    have he : x=a ∧ y=b ∧ z=c := by
      rcases abc x hv with ⟨qx,xs⟩|⟨qx,xs⟩|⟨qx,xs⟩ <;>
        rcases abc y hy with ⟨qy,ys⟩|⟨qy,ys⟩|⟨qy,ys⟩ <;>
        rcases abc z hz with ⟨qz,zs⟩|⟨qz,zs⟩|⟨qz,zs⟩ <;> omega
    simpa [he.1,he.2.1,he.2.2] using hr
  · intro h
    apply List.any_eq_true.mpr
    exact ⟨(a,b,c),selected,(repairMatch _ _ _ (out _ (by simp [l,shell]))
      (out _ (by simp [l,shell])) (out _ (by simp [l,shell])) hab hbc).trans h⟩

theorem solution : allShellLabels.length = 8400 ∧ matchingShellLabels.length = 3600 ∧
    (∀ (d : Fin 15) (p : Triple), p∈thirdTriples →
      actualShellRepair (d.val+1) p=perfectMatching p) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rintro d ⟨a,b,c⟩ hm
  obtain ⟨v,hv,hsub⟩ := List.mem_flatMap.mp hm
  obtain ⟨rfl,hb,hc,hab,hbc⟩ := (tripleMem _ _ _ _ _).mp hsub
  exact shellIff _ _ _ _ (by have := d.isLt; omega) hab hbc hv hb hc
