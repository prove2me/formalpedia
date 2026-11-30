-- Prove2me | solution 2 for PositivityTheory.RgHe.Dec.inj_merge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T15:34:00.861559+00:00
-- url     : https://prove2.me/submissions/38417995-9966-422c-9dfe-f19af7844a9c

import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
import Definitions.hex_88.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_OccurrenceOfWalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
variable {n : ℕ}

theorem solution {lam : Fin (n + 1) → ℝ} {mu : Fin n → ℝ} (hl : Formalism.QuantumDeterminants.IsHCParam lam) (hm : Formalism.QuantumDeterminants.IsHCParam mu) :
    Function.Injective (Sum.elim lam mu) := by
  obtain ⟨hl1, hl2⟩ := hl
  obtain ⟨hm1, hm2⟩ := hm
  intro x y hxy
  rcases x with a | b <;> rcases y with a' | b'
  · simp only [Sum.elim_inl] at hxy; rw [hl1.injective hxy]
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr] at hxy
    obtain ⟨k, hk⟩ := hl2 a
    obtain ⟨k', hk'⟩ := hm2 b'
    push_cast at hk hk'
    have h2 : (((k - k') * 2 : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
    have h3 := Int.cast_injective h2
    omega
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr] at hxy
    obtain ⟨k, hk⟩ := hl2 a'
    obtain ⟨k', hk'⟩ := hm2 b
    push_cast at hk hk'
    have h2 : (((k - k') * 2 : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
    have h3 := Int.cast_injective h2
    omega
  · simp only [Sum.elim_inr] at hxy; rw [hm1.injective hxy]

