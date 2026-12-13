-- Prove2me | solution 1 for RefractedLevy2010.cor22
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:31:55.663904+00:00
-- url     : https://prove2.me/submissions/e2eed682-2677-4708-a496-a16385966ccc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_5a.hex_4b.Thm_RefractedLevy2010_theorem6_full
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_dd.hex_87.Thm_RefractedLevy2010_Bridges_noOccupationAtomFromZeroSingleton
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∀ a : ℝ, NoOccupationAtom P U a := by
  letI := X.isProbability
  intro a
  obtain ⟨W,V,p,r,hW,hV,hp,hr,_⟩ := RefractedLevy2010.scalePair X δ hδ 1 zero_le_one
  obtain ⟨_,_,hden⟩ := RefractedLevy2010.theorem6_full X hcomplete δ hδ b x U hU 1
    zero_lt_one W V hW hV p r hp hr
  apply RefractedLevy2010.Bridges.noOccupationAtomFromZeroSingleton P U hU.2.1 1 a
  rw [hden {a} (measurableSet_singleton a)]
  simp
