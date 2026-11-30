-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.completedExtremaUniqueOfSeparatedGlobalSupremaV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:24:56.796946+00:00
-- url     : https://prove2.me/submissions/97b87289-d49a-46e7-8daa-cc09c797b58e

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
open Set
open scoped NNReal
set_option autoImplicit false

/-- Two distinct completed maximum epochs force equal maxima on two
separated subintervals, with endpoints chosen from any dense time grid. -/
theorem solution (f : NNReal → Real) (e : NNReal)
    (d : Nat → NNReal)
    (hd : ∀ a b : NNReal, a < b → ∃ i : Nat, a < d i ∧ d i < b)
    (hb : BddAbove (f '' Icc 0 e))
    (hsep : ∀ i j : Nat, d i < d j → d j ≤ e →
      ¬ (sSup (f '' Icc 0 (d i)) = sSup (f '' Icc 0 e) ∧
        sSup (f '' Icc (d j) e) = sSup (f '' Icc 0 e))) :
    Set.Subsingleton {r : NNReal | r ≤ e ∧
      ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e ∧
        |(u : Real)-(r : Real)| < eps ∧ sSup (f '' Icc 0 e)-eps < f u} := by
  let H := sSup (f '' Icc 0 e)
  let S := {r : NNReal | r ≤ e ∧
    ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e ∧
      |(u : Real)-(r : Real)| < eps ∧ H-eps < f u}
  have hbad (r s : NNReal) (hr : r ∈ S) (hs : s ∈ S) (hrs : r < s) : False := by
    obtain ⟨i,hri,his⟩ := hd r s hrs
    obtain ⟨j,hij,hjs⟩ := hd (d i) s his
    have hje := hjs.le.trans hs.1
    let A := f '' Icc 0 (d i)
    let B := f '' Icc (d j) e
    have hAs : A ⊆ f '' Icc 0 e := by
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨u,⟨hu.1,hu.2.trans (hij.le.trans hje)⟩,rfl⟩
    have hBs : B ⊆ f '' Icc 0 e := by
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨u,⟨zero_le,hu.2⟩,rfl⟩
    have hAb : BddAbove A := hb.mono hAs
    have hBb : BddAbove B := hb.mono hBs
    have hAne : A.Nonempty := ⟨f 0,0,⟨le_rfl,zero_le⟩,rfl⟩
    have hBne : B.Nonempty := ⟨f (d j),d j,⟨le_rfl,hje⟩,rfl⟩
    have hA : sSup A = H := by
      apply le_antisymm
      · exact csSup_le hAne fun x hx => le_csSup hb (hAs hx)
      · by_contra! hlt
        let eps := min (((d i : NNReal) : Real)-(r : Real)) (H-sSup A)
        have heps : 0 < eps := lt_min (sub_pos.mpr (by exact_mod_cast hri))
          (sub_pos.mpr hlt)
        obtain ⟨u,hu,hclose,hval⟩ := hr.2 eps heps
        have hUi : u ≤ d i := by
          apply NNReal.coe_le_coe.mp
          rw [abs_lt] at hclose
          have hh := min_le_left (((d i : NNReal) : Real)-(r : Real)) (H-sSup A)
          change eps ≤ _ at hh
          linarith
        have hval' : f u ≤ sSup A := le_csSup hAb ⟨u,⟨zero_le,hUi⟩,rfl⟩
        have hh := min_le_right (((d i : NNReal) : Real)-(r : Real)) (H-sSup A)
        change eps ≤ _ at hh
        linarith
    have hB : sSup B = H := by
      apply le_antisymm
      · exact csSup_le hBne fun x hx => le_csSup hb (hBs hx)
      · by_contra! hlt
        let eps := min ((s : Real)-((d j : NNReal) : Real)) (H-sSup B)
        have heps : 0 < eps := lt_min (sub_pos.mpr (by exact_mod_cast hjs))
          (sub_pos.mpr hlt)
        obtain ⟨u,hu,hclose,hval⟩ := hs.2 eps heps
        have hJu : d j ≤ u := by
          apply NNReal.coe_le_coe.mp
          rw [abs_lt] at hclose
          have hh := min_le_left ((s : Real)-((d j : NNReal) : Real)) (H-sSup B)
          change eps ≤ _ at hh
          linarith
        have hval' : f u ≤ sSup B := le_csSup hBb ⟨u,⟨hJu,hu⟩,rfl⟩
        have hh := min_le_right ((s : Real)-((d j : NNReal) : Real)) (H-sSup B)
        change eps ≤ _ at hh
        linarith
    exact hsep i j hij hje ⟨hA,hB⟩
  intro r hr s hs
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact hbad r s hr hs hlt
  · exact hbad s r hs hr hlt
