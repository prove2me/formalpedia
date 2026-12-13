-- Prove2me | Theorems.hex_41.hex_18.Thm_RefractedLevy2010_Bridges_poissonInterpolantDonskerRescaling
-- name    : RefractedLevy2010.Bridges.poissonInterpolantDonskerRescaling
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:00:02.847359+00:00
-- url     : https://prove2.me/theorems/4118c024-86e4-5107-89eb-40fca9c64e62
-- title:
--   Exact time rescaling between the Poisson interpolant and the Donsker path
-- statement:
--   Exact time rescaling between the Poisson interpolant and the Donsker path.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Definitions.hex_30.hex_80.Def_DurrettProbability_Donsker
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
open MeasureTheory Set Filter DurrettProbability
open scoped Topology NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.poissonInterpolantDonskerRescaling {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (T n : ℕ) (hT : 0<T) (hn : 0<n) (ω : Ω) (s : ℝ) (hs : s∈Icc 0 (T:ℝ)) :
    let u := (n:ℝ)^2*s
    let k : ℝ := (⌊u⌋₊:ℕ)
    let v := u-k
    let τ : Icc (0:ℝ) 1 :=
      ⟨s/T,div_nonneg hs.1 (Nat.cast_nonneg _),(div_le_one (Nat.cast_pos.mpr hT)).mpr hs.2⟩
    ((1-v)*(N ω k-k)+v*(N ω (k+1)-(k+1)))/(n:ℝ) =
      Real.sqrt T * (walkPath (fun j w => N w ((j:ℝ)+1)-N w j-1) (n^2*T) ω) τ  := by sorry
