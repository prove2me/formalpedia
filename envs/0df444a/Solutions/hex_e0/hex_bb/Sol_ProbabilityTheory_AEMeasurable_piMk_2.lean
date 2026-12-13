-- Prove2me | solution 2 for ProbabilityTheory.AEMeasurable.piMk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:42.402245+00:00
-- url     : https://prove2.me/submissions/1f98703f-8e99-4d27-aaa2-9c551cef84a6

module
public import Mathlib.Probability.IdentDistrib
public import Definitions.hex_ea.hex_3f.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_MeasureTheory_Constructions_Pi
public import Definitions.hex_9c.hex_a7.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_Probability_Independence_Basic
public import Definitions.hex_c9.hex_37.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_Probability_IdentDistrib
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Measure Filter Set
open scoped Topology MeasureTheory ENNReal NNReal
attribute [symm] ProbabilityTheory.IdentDistrib.symm
variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]
open MeasureTheory ProbabilityTheory Function Set
open ProbabilityTheory
universe u u' v
variable {Ω Ω' α ι β β' T : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {mβ : MeasurableSpace β} {μ : Measure Ω} {ν : Measure Ω'} {f g : Ω
    → β} {f' g' : Ω' → β}
theorem solution
    {I : Type*} [Countable I] {F : I → Ω → β} (hF : ∀ i,
  AEMeasurable (F i) μ) :
    AEMeasurable (fun x i => F i x) μ := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold AEMeasurable; first | fun_prop | continuity | measurability | simp_all | aesop)
