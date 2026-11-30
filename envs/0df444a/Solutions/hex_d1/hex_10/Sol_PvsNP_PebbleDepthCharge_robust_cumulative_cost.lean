-- Prove2me | solution 1 for PvsNP.PebbleDepthCharge.robust_cumulative_cost
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T16:32:12.520414+00:00
-- url     : https://prove2.me/submissions/adf4bf9d-fa99-415d-a87f-68141861145e

import Mathlib

open scoped BigOperators

set_option autoImplicit false

namespace DepthRobustPebblingAux

variable {V : Type} [DecidableEq V]

/-- At each earlier tick, a pebble lies on the path at an index no farther
back than the number of elapsed ticks. Pebbles may persist without a move. -/
theorem backward_path (pebbles : ℕ → Finset V) (edge : V → V → Prop)
    (empty : pebbles 0 = ∅)
    (legal : ∀ tick u v, edge u v → v ∈ pebbles (tick+1) →
      v ∉ pebbles tick → u ∈ pebbles tick)
    (path : ℕ → V) {last tick : ℕ}
    (linked : ∀ i < last, edge (path i) (path (i+1)))
    (finish : path last ∈ pebbles tick)
    {back : ℕ} (bound : back ≤ last) :
    ∃ i ≤ last, last-back ≤ i ∧ path i ∈ pebbles (tick-back) := by
  induction back with
  | zero => exact ⟨last, le_rfl, by simp, by simpa using finish⟩
  | succ back ih =>
      obtain ⟨i, hi, hl, hp⟩ := ih (by omega)
      have pos : 0 < tick-back := by
        by_contra! zero
        have z : tick-back = 0 := by omega
        simp [z,empty] at hp
      have before : tick-back = (tick-(back+1))+1 := by omega
      rw [before] at hp
      by_cases stays : path i ∈ pebbles (tick-(back+1))
      · exact ⟨i, hi, by omega, stays⟩
      · have nz : 0 < i := by omega
        have arc : edge (path (i-1)) (path i) := by
          have eq : i-1+1 = i := by omega
          simpa only [eq] using linked (i-1) (by omega)
        refine ⟨i-1, by omega, by omega, ?_⟩
        exact legal _ _ _ arc hp stays

private theorem residue_complete {d tick : ℕ} (dp : 0 < d) (room : d-1 ≤ tick) :
    Function.Surjective (fun back : Fin d =>
      (⟨(tick-back.val)%d, Nat.mod_lt _ dp⟩ : Fin d)) := by
  apply Finite.injective_iff_surjective.mp
  intro i j eq
  have meq : (tick-i.val)%d = (tick-j.val)%d := congrArg Fin.val eq
  apply Fin.ext
  suffices ordered : ∀ (x y : Fin d), x.val ≤ y.val →
        (tick-x.val)%d = (tick-y.val)%d → x.val = y.val by
    rcases le_total i.val j.val with h | h
    · exact ordered i j h meq
    · exact (ordered j i h meq.symm).symm
  intro x y h same
  have tx : x.val ≤ tick := by have := x.isLt; omega
  have ty : y.val ≤ tick := by have := y.isLt; omega
  have modeq : tick-y.val ≡ tick-x.val [MOD d] := same.symm
  obtain ⟨q, proof⟩ := (Nat.modEq_iff_exists_eq_add (by omega)).mp modeq
  by_cases eq0 : q = 0
  · simp only [eq0, mul_zero, add_zero] at proof
    omega
  · have minq : d ≤ d*q := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero eq0)
    have := y.isLt
    omega

/-- The union of one residue class of a finite pebbling meets every
path of the specified length, and costs at most the averaged pebble count. -/
theorem covered_cut (pebbles : ℕ → Finset V) (edge : V → V → Prop)
    (empty : pebbles 0 = ∅)
    (legal : ∀ tick u v, edge u v → v ∈ pebbles (tick+1) →
      v ∉ pebbles tick → u ∈ pebbles tick)
    (steps last : ℕ)
    (visited : ∀ v : V, ∃ tick ≤ steps, v ∈ pebbles tick) :
    ∃ cut : Finset V,
      (last+1)*cut.card ≤ ∑ tick ∈ Finset.range (steps+1), (pebbles tick).card ∧
      ∀ path : ℕ → V, (∀ i < last, edge (path i) (path (i+1))) →
        ∃ i ≤ last, path i ∈ cut := by
  let residue (t : ℕ) : Fin (last+1) := ⟨t%(last+1), Nat.mod_lt _ (by omega)⟩
  let ticks := Finset.range (steps+1)
  let pick (r : Fin (last+1)) := ticks.filter (fun t => residue t = r)
  let weight (r : Fin (last+1)) := ∑ t ∈ pick r, (pebbles t).card
  let cut (r : Fin (last+1)) := (pick r).biUnion pebbles
  have total : (∑ r, weight r) = ∑ t ∈ ticks, (pebbles t).card := by
    exact Finset.sum_fiberwise _ _ _
  obtain ⟨r, _, minimal⟩ :=
    Finset.exists_min_image Finset.univ weight (Finset.univ_nonempty : (Finset.univ : Finset (Fin (last+1))).Nonempty)
  refine ⟨cut r, ?_, ?_⟩
  · have cardBound : (cut r).card ≤ weight r := Finset.card_biUnion_le
    calc
      (last+1)*(cut r).card ≤ (last+1)*weight r :=
        Nat.mul_le_mul_left _ cardBound
      _ = ∑ _r : Fin (last+1), weight r := by simp
      _ ≤ ∑ r, weight r := Finset.sum_le_sum minimal
      _ = _ := total
  · intro path linked
    obtain ⟨tick, tickBound, finish⟩ := visited (path last)
    have room : last ≤ tick := by
      obtain ⟨i, _, _, hp⟩ := backward_path pebbles edge empty legal path linked finish (le_rfl (a := last))
      by_contra! h
      have z : tick-last = 0 := by omega
      simp [z,empty] at hp
    obtain ⟨back, hit⟩ := residue_complete (d := last+1) (by omega) (by omega : (last+1)-1 ≤ tick) r
    obtain ⟨i, hi, _, hp⟩ := backward_path pebbles edge empty legal path linked finish (by have := back.isLt; omega : back.val ≤ last)
    refine ⟨i,hi,Finset.mem_biUnion.mpr ⟨tick-back.val, ?_, hp⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hit⟩

/-- Depth robustness lower-bounds the cumulative cost of even parallel
black pebbling. The surviving path has exactly \(last+1\) vertices. -/
theorem robust_cumulative_cost (pebbles : ℕ → Finset V) (edge : V → V → Prop)
    (empty : pebbles 0 = ∅)
    (legal : ∀ tick u v, edge u v → v ∈ pebbles (tick+1) →
      v ∉ pebbles tick → u ∈ pebbles tick)
    (steps last deletions : ℕ)
    (visited : ∀ v : V, ∃ tick ≤ steps, v ∈ pebbles tick)
    (robust : ∀ removed : Finset V, removed.card ≤ deletions →
      ∃ path : ℕ → V, (∀ i < last, edge (path i) (path (i+1))) ∧
        (∀ i ≤ last, path i ∉ removed)) :
    (last+1)*deletions < ∑ tick ∈ Finset.range (steps+1), (pebbles tick).card := by
  obtain ⟨cut, bound, meets⟩ := covered_cut pebbles edge empty legal steps last visited
  have lt : deletions < cut.card := by
    by_contra! h
    obtain ⟨path, edges, avoids⟩ := robust cut h
    obtain ⟨i, hi, hp⟩ := meets path edges
    exact avoids i hi hp
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt (by omega)) bound

end DepthRobustPebblingAux

theorem solution {V : Type} [DecidableEq V] (pebbles : ℕ → Finset V) (edge : V → V → Prop)
    (empty : pebbles 0 = ∅)
    (legal : ∀ tick u v, edge u v → v ∈ pebbles (tick+1) →
      v ∉ pebbles tick → u ∈ pebbles tick)
    (steps last deletions : ℕ)
    (visited : ∀ v : V, ∃ tick ≤ steps, v ∈ pebbles tick)
    (robust : ∀ removed : Finset V, removed.card ≤ deletions →
      ∃ path : ℕ → V, (∀ i < last, edge (path i) (path (i+1))) ∧
        (∀ i ≤ last, path i ∉ removed)) :
    (last+1)*deletions < ∑ tick ∈ Finset.range (steps+1), (pebbles tick).card :=
  DepthRobustPebblingAux.robust_cumulative_cost pebbles edge empty legal steps last deletions visited robust

#print axioms solution
