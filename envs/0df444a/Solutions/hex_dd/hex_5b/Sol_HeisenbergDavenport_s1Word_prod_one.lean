-- Prove2me | solution 1 for HeisenbergDavenport.s1Word_prod_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:06:13.919021+00:00
-- url     : https://prove2.me/submissions/9141e2f5-ccc8-4e66-9768-e59f3623e774

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (k : Nat) (hk : 1 ≤ k) :
    HEqMod k (hprod k (s1Word k)) hone := by
  have hx : ∀ l1 l2 : List HElem, vecXSum (l1 ++ l2) = vecXSum l1 + vecXSum l2 := by
    intro l1 l2; induction l1 with
    | nil => simp [vecXSum]
    | cons g gs ih => simp only [List.cons_append, vecXSum, ih]; omega
  have hy : ∀ l1 l2 : List HElem, vecYSum (l1 ++ l2) = vecYSum l1 + vecYSum l2 := by
    intro l1 l2; induction l1 with
    | nil => simp [vecYSum]
    | cons g gs ih => simp only [List.cons_append, vecYSum, ih]; omega
  have hc : ∀ l1 l2 : List HElem, centralSum (l1 ++ l2) = centralSum l1 + centralSum l2 := by
    intro l1 l2; induction l1 with
    | nil => simp [centralSum]
    | cons g gs ih => simp only [List.cons_append, centralSum, ih]; omega
  have ha : ∀ l1 l2 : List HElem, areaSum (l1 ++ l2) =
      areaSum l1 + areaSum l2 + (vecXSum l1 * vecYSum l2 - vecYSum l1 * vecXSum l2) := by
    intro l1 l2
    induction l1 with
    | nil => simp [areaSum, vecXSum, vecYSum]
    | cons g gs ih =>
      simp only [List.cons_append, areaSum, ih, hx, hy, vecXSum, vecYSum]
      grind
  have rx : ∀ (n : Nat) (g : HElem), vecXSum (List.replicate n g) = (n : Int) * g.x := by
    intro n g; induction n with
    | zero => simp [vecXSum]
    | succ n ih => simp only [List.replicate, vecXSum, ih]; grind
  have ry : ∀ (n : Nat) (g : HElem), vecYSum (List.replicate n g) = (n : Int) * g.y := by
    intro n g; induction n with
    | zero => simp [vecYSum]
    | succ n ih => simp only [List.replicate, vecYSum, ih]; grind
  have rc : ∀ (n : Nat) (g : HElem), centralSum (List.replicate n g) = (n : Int) * g.a := by
    intro n g; induction n with
    | zero => simp [centralSum]
    | succ n ih => simp only [List.replicate, centralSum, ih]; grind
  have ra : ∀ (n : Nat) (g : HElem), areaSum (List.replicate n g) = 0 := by
    intro n g; induction n with
    | zero => simp [areaSum]
    | succ n ih => simp only [List.replicate, areaSum, ih, rx, ry]; grind
  have hpe : ∀ l : List HElem, hprod k l = ⟨vecXSum l, vecYSum l, centralSum l + inv2 k * areaSum l⟩ := by
    intro l
    induction l with
    | nil => simp [hprod, hone, vecXSum, vecYSum, centralSum, areaSum]
    | cons g gs ih =>
      simp only [hprod, ih, hmul, det2, vecXSum, vecYSum, centralSum, areaSum, HElem.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> first | trivial | omega | grind
  have hk' : ((2 * k - 1 : Nat) : Int) = 2 * (k : Int) - 1 := by omega
  unfold HEqMod hmod
  rw [hpe]
  simp only [s1Word, ha, hx, hy, hc, rx, ry, rc, ra, areaSum, vecXSum, vecYSum, centralSum,
    hxElem, hyElem, hzElem, hxzElem, hyzElem, hx2zElem, hone, HElem.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    apply Int.emod_eq_zero_of_dvd
    first
      | exact ⟨1, by unfold pInt; (try unfold inv2); grind⟩
      | exact ⟨2, by unfold pInt; (try unfold inv2); grind⟩
      | exact ⟨0, by unfold pInt; (try unfold inv2); grind⟩
      | exact ⟨((k : Int) + 1) * (2 * k + 1), by unfold pInt; (try unfold inv2); grind⟩
