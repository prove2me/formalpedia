-- Prove2me | solution 2 for ProbabilityTheory.Copula.toMeasure_ofMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:28:27.568372+00:00
-- url     : https://prove2.me/submissions/70ced336-d3da-4e4a-99c1-bf560e5482d1

module
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Definitions.hex_b0.hex_5b.Def_LeanPool_Copula_Basic
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped unitInterval
open ProbabilityTheory
open ProbabilityTheory.Copula
variable {d : ℕ}
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (X : Ω → Fin d → I) (hX : Measurable X)
    (hmarg : ∀ i, μ.toMeasure.map (fun ω => X ω i) = volume) :
    (ofMap μ X hX hmarg).toMeasure = μ.toMeasure.map X := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ofMap; try unfold toMeasure; try unfold toMeasure.map; first | fun_prop | continuity | measurability | simp_all | aesop)
