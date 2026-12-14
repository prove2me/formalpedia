-- Prove2me | solution 1 for NetBilinear.base_arc_cancelled
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:15.444081+00:00
-- url     : https://prove2.me/submissions/1570e799-d892-4fcf-8105-df7f703c6024

import Mathlib
import Definitions.hex_ea.hex_95.Def_NetBilinear_Network
import Definitions.hex_ad.hex_d2.Def_NetBilinear_IsECRAssignmentOne
import Definitions.hex_42.hex_ef.Def_NetBilinear_Network_IsECRAssignment

open NetBilinear

theorem solution {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : Network V A) (Itil : Finset V) (T : G.underlying.Subgraph)
    (hT : T.verts = (Itil : Set V)) (hTree : T.coe.IsTree) (l : A)
    (hl : Xor (G.tail l ∈ Itil) (G.head l ∈ Itil))
    (I1 I2 : Finset V) (hdisj : Disjoint I1 I2) (hunion : I1 ∪ I2 = Itil) (s : Sign) :
    (G.head l ∈ Itil →
        IsCancelled G.incRow l s (rowsWith s I1) (rowsWith s.flip I2)
          (fun _ => 1) (fun _ => 1) l) ∧
    (G.tail l ∈ Itil →
        IsCancelled G.incRow l s.flip (rowsWith s I1) (rowsWith s.flip I2)
          (fun _ => 1) (fun _ => 1) l) := by
  let f (i : V) : ℝ := (if G.tail l = i then 1 else 0) - (if G.head l = i then 1 else 0)
  have rowSum (u : Sign) (X : Finset V) :
      ∑ r ∈ rowsWith u X, G.incRow r l = u.toReal * ∑ i ∈ X, f i := by
    unfold rowsWith
    rw [Finset.sum_image, Finset.mul_sum]
    · rfl
    · exact fun _ _ _ _ h => congrArg Prod.fst h
  have flip : s.flip.toReal = -s.toReal := by cases s <;> simp [Sign.flip, Sign.toReal]
  have coef (σ : Sign) :
      aggCoef G.incRow l σ (rowsWith s I1) (rowsWith s.flip I2)
        (fun _ => 1) (fun _ => 1) l =
      σ.toReal + s.toReal * ∑ i ∈ Itil, f i := by
    simp only [aggCoef, baseContrib, if_true, one_mul, rowSum, flip]
    rw [← hunion, Finset.sum_union hdisj]
    ring
  have incidence : ∑ i ∈ Itil, f i =
      (if G.tail l ∈ Itil then (1 : ℝ) else 0) - (if G.head l ∈ Itil then 1 else 0) := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  have created (σ : Sign) : baseContrib l σ l ≠ 0 := by
    cases σ <;> simp [baseContrib, Sign.toReal]
  constructor
  · intro hh
    have ht : G.tail l ∉ Itil := (xor_iff_not_iff'.mp hl).mpr hh
    refine ⟨Or.inl (created s), ?_⟩
    simp [coef, incidence, ht, hh]
  · intro ht
    have hh : G.head l ∉ Itil := (xor_iff_iff_not.mp hl).mp ht
    refine ⟨Or.inl (created s.flip), ?_⟩
    simp [coef, incidence, ht, hh, flip]
