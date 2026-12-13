-- Prove2me | solution 1 for RefractedLevy2010.Bridges.lowerDensityFromBandExhaustion
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:20:29.492213+00:00
-- url     : https://prove2.me/submissions/ef4e8fb1-748a-437d-bf66-fea76dde5ff2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_c4.hex_cf.Thm_RefractedLevy2010_Bridges_occupationClockExhaustion
import Theorems.hex_86.hex_33.Thm_RefractedLevy2010_Bridges_upperClockExhaustion
import Theorems.hex_a4.hex_d1.Thm_RefractedLevy2010_Bridges_occupationDensityLimitUniform
import Theorems.hex_95.hex_78.Thm_RefractedLevy2010_Bridges_farUpperBandDensityAnalysis
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 750000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x q : ℝ) (hδ : Standing X δ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p) (hr : IsRoot (fun θ => X.ψ θ-δ*θ) q r)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (hBand : ∀ a : ℝ, 0 < a → x ≤ a → b ≤ a →
      HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω)) (bandDensity W V δ b a x)) :
    HasDensity P U q (lower U 0) (downDensity W V δ b r x) := by
  letI := X.isProbability
  let an (n : ℕ) := (n : ℝ)+(x+b+1)
  have hA : Monotone an := by
    intro i j h
    exact add_le_add_left (by exact_mod_cast h : (i : ℝ) ≤ (j : ℝ)) _
  have hInf : Tendsto an atTop atTop :=
    tendsto_atTop_add_const_right atTop (x+b+1) tendsto_natCast_atTop_atTop
  let T := lower U 0
  let Tn (n : ℕ) (ω : Ω) := min (T ω) (upper U (an n) ω)
  have hTs : IsStoppingTime 𝓕 T := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 0).2
  have hTns (n : ℕ) : IsStoppingTime 𝓕 (Tn n) :=
    hTs.min (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 (an n)).1
  have hTm := hTs.measurable.mono hTs.measurableSpace_le le_rfl
  have hTnm (n : ℕ) := (hTns n).measurable.mono (hTns n).measurableSpace_le le_rfl
  obtain ⟨hMono,hSup⟩ := Bridges.upperClockExhaustion U hU.2.1.2.1 hU.2.1.2.2 an hA hInf T
  have hOL := Bridges.occupationClockExhaustion P U hU.2.1.1 q Tn T hTnm hMono hSup
  obtain ⟨hPt,M,hM,hBd⟩ := Bridges.farUpperBandDensityAnalysis X δ b x q hδ hb hx hq W V hW hV p r hp hr
  refine Bridges.occupationDensityLimitUniform P U hU.2.1.1 T hTm Tn q
    (fun n => bandDensity W V δ b (an n) x) (downDensity W V δ b r x) ?_
    (fun y => (hPt y).comp hInf) ⟨M,hM,hInf.eventually hBd⟩ hOL
  intro n
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  exact hBand (an n) (by dsimp [an]; linarith) (by dsimp [an]; linarith)
    (by dsimp [an]; linarith)
