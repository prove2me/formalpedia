-- Prove2me | solution 1 for ConstrainedTrading.mnatConcave_sum_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T00:12:03.412528+00:00
-- url     : https://prove2.me/submissions/a017b056-2725-46d7-961d-34945f5bacf3

import Mathlib
import Definitions.hex_28.hex_18.Def_ConstrainedTrading_MNatConcave

open DiscreteConvex.MConvexSetsB

namespace ConstrainedTrading.SumDisjointAux

variable {E ι : Type*}

theorem sum_ne_bot [DecidableEq ι] {s : Finset ι} {a : ι → WithBot ℝ} (h : ∑ i ∈ s, a i ≠ ⊥) (i : ι)
    (hi : i ∈ s) : a i ≠ ⊥ := by
  intro hb
  apply h
  rw [← Finset.add_sum_erase _ _ hi, hb, WithBot.bot_add]

theorem key [Fintype ι] [DecidableEq ι] (g : E → ι) (f : (i : ι) → ({e // g e = i} → ℤ) → WithBot ℝ) (i0 : ι)
    (x x' y y' : E → ℤ)
    (hx : ∀ i, i ≠ i0 → (fun e : {e // g e = i} => x' e.1) = fun e => x e.1)
    (hy : ∀ i, i ≠ i0 → (fun e : {e // g e = i} => y' e.1) = fun e => y e.1)
    (h : f i0 (fun e => x e.1) + f i0 (fun e => y e.1) ≤
      f i0 (fun e => x' e.1) + f i0 (fun e => y' e.1)) :
    (∑ i, f i (fun e : {e // g e = i} => x e.1)) + ∑ i, f i (fun e : {e // g e = i} => y e.1) ≤
      (∑ i, f i (fun e : {e // g e = i} => x' e.1)) +
        ∑ i, f i (fun e : {e // g e = i} => y' e.1) := by
  have hm := Finset.mem_univ i0
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm,
    ← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
  have hX : ∑ i ∈ Finset.univ.erase i0, f i (fun e : {e // g e = i} => x' e.1) =
      ∑ i ∈ Finset.univ.erase i0, f i (fun e : {e // g e = i} => x e.1) :=
    Finset.sum_congr rfl fun i hi => by rw [hx i (Finset.ne_of_mem_erase hi)]
  have hY : ∑ i ∈ Finset.univ.erase i0, f i (fun e : {e // g e = i} => y' e.1) =
      ∑ i ∈ Finset.univ.erase i0, f i (fun e : {e // g e = i} => y e.1) :=
    Finset.sum_congr rfl fun i hi => by rw [hy i (Finset.ne_of_mem_erase hi)]
  rw [hX, hY]
  have := add_le_add_right h ((∑ i ∈ Finset.univ.erase i0, f i (fun e : {e // g e = i} => x e.1)) +
    ∑ i ∈ Finset.univ.erase i0, f i (fun e : {e // g e = i} => y e.1))
  convert this using 1 <;> abel

theorem charVec_sub [DecidableEq E] (g : E → ι) (u : E) (e : {e // g e = g u}) :
    CharVec u e.1 = CharVec (⟨u, rfl⟩ : {e // g e = g u}) e := by
  simp only [CharVec, Subtype.ext_iff]

theorem charVec_other [DecidableEq E] (g : E → ι) (u : E) (i : ι) (hi : i ≠ g u) (e : {e // g e = i}) :
    CharVec u e.1 = 0 := by
  have : e.1 ≠ u := fun h => hi (by rw [← e.2, h])
  simp [CharVec, this]

end ConstrainedTrading.SumDisjointAux

open ConstrainedTrading ConstrainedTrading.SumDisjointAux in
theorem solution {E ι : Type*} [Fintype ι] [DecidableEq E] [DecidableEq ι]
    (g : E → ι) (f : (i : ι) → ({e // g e = i} → ℤ) → WithBot ℝ)
    (hf : ∀ i, MNatConcave (f i)) :
    MNatConcave (fun y : E → ℤ => ∑ i, f i (fun e : {e // g e = i} => y e.1)) := by
  intro x y hx hy u hu
  have hx0 := sum_ne_bot hx (g u) (Finset.mem_univ _)
  have hy0 := sum_ne_bot hy (g u) (Finset.mem_univ _)
  have hu' : (⟨u, rfl⟩ : {e // g e = g u}) ∈ SuppPos (fun e : {e // g e = g u} => x e.1)
      (fun e => y e.1) := hu
  rcases hf (g u) _ _ hx0 hy0 _ hu' with h | ⟨v, hv, h⟩
  · left
    refine key g f (g u) x (fun w => x w - CharVec u w) y (fun w => y w + CharVec u w) ?_ ?_ ?_
    · intro i hi; funext e; simp [charVec_other g u i hi]
    · intro i hi; funext e; simp [charVec_other g u i hi]
    · simpa only [charVec_sub] using h
  · right
    refine ⟨v.1, hv, ?_⟩
    have hv1 : g v.1 = g u := v.2
    refine key g f (g u) x (fun w => x w - CharVec u w + CharVec v.1 w) y
      (fun w => y w + CharVec u w - CharVec v.1 w) ?_ ?_ ?_
    · intro i hi; funext e
      simp [charVec_other g u i hi, charVec_other g v.1 i (by rw [hv1]; exact hi)]
    · intro i hi; funext e
      simp [charVec_other g u i hi, charVec_other g v.1 i (by rw [hv1]; exact hi)]
    · have hcv : ∀ e : {e // g e = g u}, CharVec v.1 e.1 = CharVec v e := fun e => by
        simp only [CharVec, Subtype.ext_iff]
      simpa only [charVec_sub, hcv] using h
