-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.occupation_inverse_finite_from_divergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:48:07.982488+00:00
-- url     : https://prove2.me/submissions/47da5040-951e-4929-ac2a-1e93bd3a28f2

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω)
    (hD : (∫⁻ t in Ici (0 : ℝ), Y (Real.toNNReal t) w) = ⊤) (u : Time) :
    Clock.inverse (Clock.occupation Y w) (u : Mass) ≠ ⊤ := by
  let D := fun n : ℕ => Icc (0 : ℝ) (n : ℝ)
  have hMono : Monotone D := fun _ _ h => Icc_subset_Icc_right (by exact_mod_cast h)
  have hUnion : (⋃ n, D n) = Ici (0 : ℝ) := by
    ext t
    constructor
    · exact fun ht => ((mem_iUnion.mp ht).choose_spec).1
    · intro ht
      obtain ⟨n,hn⟩ := exists_nat_ge t
      exact mem_iUnion.mpr ⟨n,ht,hn⟩
  have hAll : (⨆ n : ℕ, Clock.occupation Y w (n : Time)) = ⊤ := by
    have hStep (n : ℕ) : Clock.occupation Y w (n : Time) =
        ∫⁻ s in D n, Y s.toNNReal w := by simp [Clock.occupation, D]
    simp_rw [hStep]
    rw [← setLIntegral_iUnion_of_directed _ hMono.directed_le, hUnion, hD]
  have he : ∃ n : ℕ, (u : Mass) < Clock.occupation Y w (n : Time) := by
    by_contra! h
    have hle := iSup_le h
    rw [hAll] at hle
    exact ENNReal.coe_ne_top (top_unique hle)
  obtain ⟨n, hn⟩ := he
  have hm : ((n : Time) : Mass) ∈
      {t : Mass | t ≠ ⊤ ∧ (u : Mass) < Clock.occupation Y w t.toNNReal} :=
    ⟨ENNReal.coe_ne_top, by simpa using hn⟩
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (sInf_le hm)
