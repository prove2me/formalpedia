-- Prove2me | solution 1 for AutobidInapprox.seq_optima_multiple
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:50:28.514348+00:00
-- url     : https://prove2.me/submissions/cf5dcbf0-cb6d-4998-a0cb-9d902d96058a

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_ea.hex_9e.Thm_AutobidInapprox_seq_optima_attained
import Theorems.hex_81.hex_93.Thm_AutobidInapprox_seq_repeat

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (T k : ℕ) (hT : 1 ≤ T) (hk : 1 ≤ k) (β : ℝ) (hβ : 0 ≤ β) :
    let R := fun T : ℕ => {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x}
    let W := fun T : ℕ => {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x}
    sSup (R T) ≤ sSup (R (k * T)) ∧ sInf (R (k * T)) ≤ sInf (R T) ∧
      sSup (W T) ≤ sSup (W (k * T)) ∧ sInf (W (k * T)) ≤ sInf (W T) := by
  intro R W
  have hkT : 1 ≤ k * T := Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨⟨m₁, x₁, h₁, hrmax⟩, ⟨m₂, x₂, h₂, hrmin⟩, ⟨m₃, x₃, h₃, hwmax⟩, ⟨m₄, x₄, h₄, hwmin⟩⟩ :=
    seq_optima_attained I hV hNR T hT β hβ
  obtain ⟨⟨n₁, y₁, g₁, grmax⟩, ⟨n₂, y₂, g₂, grmin⟩, ⟨n₃, y₃, g₃, gwmax⟩, ⟨n₄, y₄, g₄, gwmin⟩⟩ :=
    seq_optima_attained I hV hNR (k * T) hkT β hβ
  have bR : BddAbove (R (k * T)) := ⟨_, by rintro r ⟨m', x', h', rfl⟩; exact grmax m' x' h'⟩
  have bR' : BddBelow (R (k * T)) := ⟨_, by rintro r ⟨m', x', h', rfl⟩; exact grmin m' x' h'⟩
  have bW : BddAbove (W (k * T)) := ⟨_, by rintro w ⟨m', x', h', rfl⟩; exact gwmax m' x' h'⟩
  have bW' : BddBelow (W (k * T)) := ⟨_, by rintro w ⟨m', x', h', rfl⟩; exact gwmin m' x' h'⟩
  have eR1 : sSup (R T) = I.seqRevenue T m₁ x₁ :=
    IsGreatest.csSup_eq ⟨⟨m₁, x₁, h₁, rfl⟩, by rintro r ⟨m', x', h', rfl⟩; exact hrmax m' x' h'⟩
  have eR2 : sInf (R T) = I.seqRevenue T m₂ x₂ :=
    IsLeast.csInf_eq ⟨⟨m₂, x₂, h₂, rfl⟩, by rintro r ⟨m', x', h', rfl⟩; exact hrmin m' x' h'⟩
  have eW3 : sSup (W T) = I.seqWelfare T x₃ :=
    IsGreatest.csSup_eq ⟨⟨m₃, x₃, h₃, rfl⟩, by rintro w ⟨m', x', h', rfl⟩; exact hwmax m' x' h'⟩
  have eW4 : sInf (W T) = I.seqWelfare T x₄ :=
    IsLeast.csInf_eq ⟨⟨m₄, x₄, h₄, rfl⟩, by rintro w ⟨m', x', h', rfl⟩; exact hwmin m' x' h'⟩
  obtain ⟨r1, r1R, -⟩ := seq_repeat I T k hk β m₁ x₁ h₁
  obtain ⟨r2, r2R, -⟩ := seq_repeat I T k hk β m₂ x₂ h₂
  obtain ⟨r3, -, r3W⟩ := seq_repeat I T k hk β m₃ x₃ h₃
  obtain ⟨r4, -, r4W⟩ := seq_repeat I T k hk β m₄ x₄ h₄
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eR1, ← r1R]; exact le_csSup bR ⟨_, _, r1, rfl⟩
  · rw [eR2, ← r2R]; exact csInf_le bR' ⟨_, _, r2, rfl⟩
  · rw [eW3, ← r3W]; exact le_csSup bW ⟨_, _, r3, rfl⟩
  · rw [eW4, ← r4W]; exact csInf_le bW' ⟨_, _, r4, rfl⟩
