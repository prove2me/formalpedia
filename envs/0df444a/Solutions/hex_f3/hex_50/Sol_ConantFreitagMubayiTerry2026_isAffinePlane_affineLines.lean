-- Prove2me | solution 1 for ConantFreitagMubayiTerry2026.isAffinePlane_affineLines
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:10:46.139175+00:00
-- url     : https://prove2.me/submissions/0bc3dd31-6fc4-49cb-9d1b-befbad8d8b08

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026.Aff

open ConantFreitagMubayiTerry2026

variable {F : Type} [Field F] {mul : F → F → F}

lemma mul_sub_left (h : IsPresemifieldMul mul) (x x' y : F) :
    mul (x - x') y = mul x y - mul x' y := by
  have := h.1 (x - x') x' y
  rw [sub_add_cancel] at this
  rw [this]; ring

lemma mul_sub_right (h : IsPresemifieldMul mul) (x y y' : F) :
    mul x (y - y') = mul x y - mul x y' := by
  have := h.2.1 x (y - y') y'
  rw [sub_add_cancel] at this
  rw [this]; ring

lemma inj_right (h : IsPresemifieldMul mul) {x : F} (hx : x ≠ 0) :
    Function.Injective (mul x) := by
  intro y y' hy
  have h1 : mul x (y - y') = 0 := by rw [mul_sub_right h, hy, sub_self]
  rcases h.2.2 _ _ h1 with h2 | h2
  · exact absurd h2 hx
  · exact sub_eq_zero.mp h2

lemma inj_left (h : IsPresemifieldMul mul) {m : F} (hm : m ≠ 0) :
    Function.Injective (fun x => mul x m) := by
  intro x x' hx
  have h1 : mul (x - x') m = 0 := by rw [mul_sub_left h]; exact sub_eq_zero.mpr hx
  rcases h.2.2 _ _ h1 with h2 | h2
  · exact sub_eq_zero.mp h2
  · exact absurd h2 hm

lemma surj_right [Finite F] (h : IsPresemifieldMul mul) {x : F} (hx : x ≠ 0) :
    Function.Surjective (mul x) :=
  Finite.surjective_of_injective (inj_right h hx)

lemma surj_left [Finite F] (h : IsPresemifieldMul mul) {m : F} (hm : m ≠ 0) :
    Function.Surjective (fun x => mul x m) :=
  Finite.surjective_of_injective (inj_left h hm)

theorem isAffinePlane_affineLines' [Finite F] (h : IsPresemifieldMul mul) :
    IsAffinePlane (affineLines F mul) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- partial plane
    rintro l₁ (⟨c, rfl⟩ | ⟨m, b, rfl⟩) l₂ (⟨c', rfl⟩ | ⟨m', b', rfl⟩) hne z ⟨hz1, hz2⟩ w ⟨hw1, hw2⟩
    · exfalso; apply hne
      simp only [Set.mem_setOf_eq] at hz1 hz2
      rw [← hz1, ← hz2]
    · simp only [Set.mem_setOf_eq] at hz1 hz2 hw1 hw2
      refine Prod.ext (hz1.trans hw1.symm) ?_
      rw [hz2, hw2, hz1, hw1]
    · simp only [Set.mem_setOf_eq] at hz1 hz2 hw1 hw2
      refine Prod.ext (hz2.trans hw2.symm) ?_
      rw [hz1, hw1, hz2, hw2]
    · simp only [Set.mem_setOf_eq] at hz1 hz2 hw1 hw2
      by_cases hx : z.1 = w.1
      · refine Prod.ext hx ?_
        rw [hz1, hw1, hx]
      · exfalso; apply hne
        have hd : z.1 - w.1 ≠ 0 := sub_ne_zero.mpr hx
        have hm : m = m' := by
          apply inj_right h hd
          rw [mul_sub_left h, mul_sub_left h]
          linear_combination -hz1 + hw1 + hz2 - hw2
        have hb : b = b' := by
          rw [hm] at hz1
          linear_combination hz2 - hz1
        rw [hm, hb]
  · -- joins
    intro p q hpq
    by_cases hx : p.1 = q.1
    · exact ⟨{z | z.1 = p.1}, Or.inl ⟨p.1, rfl⟩, rfl, hx.symm⟩
    · obtain ⟨m, hm⟩ := surj_right h (sub_ne_zero.mpr hx) (p.2 - q.2)
      rw [mul_sub_left h] at hm
      refine ⟨{z | z.2 = mul z.1 m + (p.2 - mul p.1 m)}, Or.inr ⟨m, _, rfl⟩, ?_, ?_⟩
      · simp only [Set.mem_setOf_eq]; ring
      · simp only [Set.mem_setOf_eq]; linear_combination hm
  · -- parallel postulate
    rintro l (⟨c, rfl⟩ | ⟨m, b, rfl⟩) p hp
    · simp only [Set.mem_setOf_eq] at hp
      refine ⟨{z | z.1 = p.1}, ⟨Or.inl ⟨p.1, rfl⟩, rfl, ?_⟩, ?_⟩
      · rw [Set.disjoint_left]
        intro z hz hz'
        simp only [Set.mem_setOf_eq] at hz hz'
        exact hp (hz'.symm.trans hz)
      · rintro l'' ⟨(⟨c'', rfl⟩ | ⟨m, b, rfl⟩), hpl, hdis⟩
        · simp only [Set.mem_setOf_eq] at hpl
          rw [hpl]
        · exfalso
          rw [Set.disjoint_left] at hdis
          exact hdis (a := (c, mul c m + b)) (show _ = _ from rfl) (show _ = _ from rfl)
    · simp only [Set.mem_setOf_eq] at hp
      refine ⟨{z | z.2 = mul z.1 m + (p.2 - mul p.1 m)}, ⟨Or.inr ⟨m, _, rfl⟩, ?_, ?_⟩, ?_⟩
      · simp only [Set.mem_setOf_eq]; ring
      · rw [Set.disjoint_left]
        intro z hz hz'
        simp only [Set.mem_setOf_eq] at hz hz'
        apply hp
        linear_combination hz - hz'
      · rintro l'' ⟨(⟨c'', rfl⟩ | ⟨m', b', rfl⟩), hpl, hdis⟩
        · exfalso
          rw [Set.disjoint_left] at hdis
          exact hdis (a := (c'', mul c'' m + b)) (show _ = _ from rfl) (show _ = _ from rfl)
        · simp only [Set.mem_setOf_eq] at hpl
          rw [Set.disjoint_left] at hdis
          have hm : m' = m := by
            by_contra hne
            obtain ⟨x, hx⟩ := surj_left h (sub_ne_zero.mpr (Ne.symm hne)) (b' - b)
            simp only at hx
            rw [mul_sub_right h] at hx
            refine hdis (a := (x, mul x m + b)) (show _ = _ from rfl) ?_
            simp only [Set.mem_setOf_eq]
            linear_combination hx
          have hb : b' = p.2 - mul p.1 m := by
            rw [hm] at hpl
            linear_combination -hpl
          rw [hm, hb]
  · -- three non-collinear points
    refine ⟨(0, 0), (1, 0), (0, 1), ?_⟩
    rintro ⟨l, (⟨c, rfl⟩ | ⟨m, b, rfl⟩), h1, h2, h3⟩
    · exact one_ne_zero (α := F) (h2.trans h1.symm)
    · exact one_ne_zero (α := F) (h3.trans h1.symm)

end ConantFreitagMubayiTerry2026.Aff

open ConantFreitagMubayiTerry2026
open scoped BigOperators

theorem solution {F : Type} [Field F] [Finite F] {mul : F → F → F}
    (h : IsPresemifieldMul mul) : IsAffinePlane (affineLines F mul) :=
  Aff.isAffinePlane_affineLines' h
