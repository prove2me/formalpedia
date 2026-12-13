-- Prove2me | solution 1 for RefractedLevy2010.Bridges.finitePoissonCountIsNatural
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:43:44.063141+00:00
-- url     : https://prove2.me/submissions/85ffeb12-296f-4286-b774-a88eab366805

import Mathlib
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

theorem solution {Ω E : Type} [MeasurableSpace E]
    (K : ℕ → Ω → ℕ) (X : ℕ → ℕ → Ω → E) (ω : Ω) (A : Set E)
    (hA : MeasurableSet A) (hFin : poissonRandomMeasure K X ω A < ⊤) :
    ∃ n : ℕ, poissonRandomMeasure K X ω A = n := by
  classical
  let f (s : ℕ) := thinnedCount K X A s ω
  let g (n : ℕ) : ℕ := ∑ s ∈ Finset.range n,f s
  have he : poissonRandomMeasure K X ω A = ⨆ n,(g n:ℝ≥0∞) := by
    rw [poissonRandomMeasure_apply hA,ENNReal.tsum_eq_iSup_nat]
    simp [g,f]
  obtain ⟨B,hB⟩ := exists_nat_ge (poissonRandomMeasure K X ω A).toReal
  have hBd : BddAbove (range g) := by
    refine ⟨B,?_⟩
    rintro j ⟨n,rfl⟩
    have hn := ENNReal.toReal_mono hFin.ne
      (show (g n:ℝ≥0∞) ≤ poissonRandomMeasure K X ω A by rw [he]; exact le_iSup (fun m => (g m:ℝ≥0∞)) n)
    exact_mod_cast ((by simpa using hn : (g n:ℝ) ≤ (poissonRandomMeasure K X ω A).toReal).trans hB)
  let C := sSup (range g)
  have HC : C ∈ range g := Nat.sSup_mem (range_nonempty _) hBd
  obtain ⟨m,hm⟩ := HC
  refine ⟨C,?_⟩
  rw [he]
  apply le_antisymm (iSup_le fun n => by exact_mod_cast le_csSup hBd (mem_range_self n)) ?_
  rw [← hm]
  exact le_iSup (fun m => (g m:ℝ≥0∞)) m
