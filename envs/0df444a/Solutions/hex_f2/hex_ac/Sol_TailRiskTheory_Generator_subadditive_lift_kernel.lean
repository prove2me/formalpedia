-- Prove2me | solution 1 for TailRiskTheory.Generator.subadditive_lift_kernel
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-13T04:36:37.723108+00:00
-- url     : https://prove2.me/submissions/2771e4a4-206e-4897-b06f-206594480277
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
import Theorems.hex_a1.hex_c7.Thm_TailRiskTheory_Generator_tail_sq_self
import Theorems.hex_5f.hex_16.Thm_TailRiskTheory_Generator_tail_sum_realize

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

namespace TailRiskTheory.Generator

/-- **Step (b) of the kernel decomposition — joint tail realization of a sum.**
Given bounded `A B`, the coupled-lift child supplies `LA LB LC` with `LC = LA + LB`
pointwise, each a `p`-tail lift of `A`, `B`, `A + B` respectively. (The single-variable
self-lift `tail_sq_self` is the trivial bottom layer of the same family: it records that
one-variable tail realization is available; the coupled statement is the genuine content.) -/
theorem tail_sum_realize_step {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (A B : Ω → ℝ) (hA : A ∈ Linf P) (hB : B ∈ Linf P) :
    ∃ (LA LB LC : Ω → ℝ), LA ∈ Linf P ∧ LB ∈ Linf P ∧ LC ∈ Linf P ∧
      IsPTailOf P p LA A ∧ IsPTailOf P p LB B ∧ IsPTailOf P p LC (fun ω => A ω + B ω) ∧
      LC = fun ω => LA ω + LB ω :=
  tail_sum_realize P p hp0 hp1 A B hA hB

/-- **Subadditive tail-lift kernel (reduction).** For a subadditive `ρ` on `L∞` and bounded
`A B`, there are `p`-tail lifts `LA ~ A`, `LB ~ B`, `LC ~ A + B` with
`ρ LC ≤ ρ LA + ρ LB`.

Proof: the coupled realization child gives the three lifts with `LC = LA + LB` pointwise;
subadditivity of `ρ` applied to that pointwise sum closes the inequality. The mathematical
content lives in the imported children (`tail_sum_realize`, with `tail_sq_self` as its
single-variable bottom layer); this file's own code is the elementary assembly. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho : (Ω → ℝ) → ℝ) (hsub : IsSubadditive P rho)
    (A B : Ω → ℝ) (hA : A ∈ Linf P) (hB : B ∈ Linf P) :
    ∃ (LA LB LC : Ω → ℝ), LA ∈ Linf P ∧ LB ∈ Linf P ∧ LC ∈ Linf P ∧
      IsPTailOf P p LA A ∧ IsPTailOf P p LB B ∧ IsPTailOf P p LC (fun ω => A ω + B ω) ∧
      rho LC ≤ rho LA + rho LB := by
  obtain ⟨LA, LB, LC, hLA, hLB, hLC, htA, htB, htC, hsum⟩ :=
    tail_sum_realize_step P p hp0 hp1 A B hA hB
  refine ⟨LA, LB, LC, hLA, hLB, hLC, htA, htB, htC, ?_⟩
  rw [hsum]
  exact hsub LA hLA LB hLB

end TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory
open TailRiskTheory.Generator
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho : (Ω → ℝ) → ℝ) (hsub : IsSubadditive P rho)
    (A B : Ω → ℝ) (hA : A ∈ Linf P) (hB : B ∈ Linf P) :
    ∃ (LA LB LC : Ω → ℝ), LA ∈ Linf P ∧ LB ∈ Linf P ∧ LC ∈ Linf P ∧
      IsPTailOf P p LA A ∧ IsPTailOf P p LB B ∧ IsPTailOf P p LC (fun ω => A ω + B ω) ∧
      rho LC ≤ rho LA + rho LB :=
  @TailRiskTheory.Generator.solution Ω _ P _ hP p hp0 hp1 rho hsub A B hA hB

#print axioms solution
