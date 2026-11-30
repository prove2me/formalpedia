-- Prove2me | solution 1 for normalized_six_point_repairs_are_star_configurations
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:31:37.561985+00:00
-- url     : https://prove2.me/submissions/ac90730c-9f85-479c-b954-8d5ea8cd0d4d

import Definitions.hex_43.hex_47.Def_B66P0304
import Mathlib.Tactic.FinCases

set_option maxRecDepth 16384
set_option maxHeartbeats 0

open P0304

private theorem compressed (d : Fin 16) : coreAgreement d.val = true := by
  fin_cases d <;> decide +kernel

private theorem pairBounds {a : Nat} {p : Nat × Nat} (h : p ∈ pairsFrom a) :
    p.1=a ∧ p.2<16 ∧ p.1<p.2 := by
  simp only [pairsFrom,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq] at h
  obtain ⟨b,⟨hb,hab⟩,rfl⟩ := h
  exact ⟨rfl,hb,hab⟩

private theorem allPairs {p : Nat × Nat} (h : p∈pairs) : p.1<16 ∧ p.2<16 ∧ p.1<p.2 := by
  simp only [pairs,List.mem_flatMap] at h
  obtain ⟨a,_,ha⟩ := h
  have hp := pairBounds (a:=a) ha
  exact ⟨by omega,hp.2.1,hp.2.2⟩

private theorem compressedSpec {p q : Nat × Nat}
    (hp : p.1<16 ∧ p.2<16 ∧ p.1<p.2) (hq : q.1<16 ∧ q.2<16 ∧ q.1<q.2) :
    minimal p q = starRepair p q := by
  have xorBound (a b : Nat) (ha : a<16) (hb : b<16) : a^^^b<16 :=
    Nat.xor_lt_two_pow (n:=4) ha hb
  have nonzero (a b : Nat) (h : a<b) : a^^^b≠0 := by
    intro z
    have eq : a=b := by
      have v := congrArg (·^^^b) z
      simpa [Nat.xor_assoc] using v
    omega
  let d : Fin 16 := ⟨pairDelta p,xorBound _ _ hp.1 hp.2.1⟩
  have hd : d.val≠0 := nonzero _ _ hp.2.2
  have e : pairDelta q∈(List.range 15).map (·+1) := by
    have eb : pairDelta q<16 := xorBound _ _ hq.1 hq.2.1
    have ez : pairDelta q≠0 := nonzero _ _ hq.2.2
    apply List.mem_map.mpr
    exact ⟨pairDelta q-1,List.mem_range.mpr (by omega),by omega⟩
  have t : p.1^^^q.1∈List.range 16 := List.mem_range.mpr (xorBound _ _ hp.1 hq.1)
  have h := compressed d
  rw [coreAgreement,show (decide (d.val=0))=false from decide_eq_false hd,Bool.false_or] at h
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h (pairDelta q) e) (p.1^^^q.1) t)

private theorem eqSlice (a : Nat) : sliceCount a = starSliceCount a := by
  unfold sliceCount starSliceCount
  congr 1
  apply List.flatMap_congr
  intro p hp
  have j := pairBounds hp
  exact List.filter_congr fun q hq => compressedSpec ⟨by omega,j.2.1,j.2.2⟩ (allPairs hq)

private theorem slices (a : Fin 16) : sliceCount a.val = sliceExpected a.val := by
  rw [eqSlice]
  fin_cases a <;> decide +kernel

private theorem agreement (a : Nat) : sliceAgreement a = true := by
  unfold sliceAgreement
  apply List.all_eq_true.mpr
  intro p hp
  apply List.all_eq_true.mpr
  intro q hq
  have j := pairBounds hp
  exact beq_iff_eq.mpr (compressedSpec ⟨by omega,j.2.1,j.2.2⟩ (allPairs hq))

private theorem counts : normalizedCount = 768 := by
  unfold normalizedCount
  calc
    _ = ∑ a : Fin 16, sliceExpected a.val := Finset.sum_congr rfl (fun a _ => slices a)
    _ = _ := by decide +kernel

private theorem allStars (d : Fin 16) : perStarAgreement d.val = true := by
  fin_cases d <;> decide +kernel

theorem solution :
    normalizedCount = 768 ∧ stars.length = 24 ∧
    (∀ d : Fin 16, perStarAgreement d.val = true) ∧
    (∀ a : Fin 16, sliceAgreement a.val = true) ∧
    zeroRelation 0 1 16 17 ∧
    zeroRelation 0 2 32 34 ∧
    zeroRelation 0 15 52 59 ∧
    zeroRelation 4 16 32 52 ∧
    zeroRelation 8 17 34 59 ∧
    (∀ x : Fin 64, parity5 x.val = decide (x.val ∈ base)) := by
  refine ⟨counts,by decide +kernel,allStars,fun a => agreement a.val,?_⟩
  simp only [zeroRelation]
  decide +kernel
