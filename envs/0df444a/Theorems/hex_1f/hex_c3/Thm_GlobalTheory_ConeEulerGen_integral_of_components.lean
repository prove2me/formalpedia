-- Prove2me | Theorems.hex_1f.hex_c3.Thm_GlobalTheory_ConeEulerGen_integral_of_components
-- name    : GlobalTheory.ConeEulerGen.integral_of_components
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:52:55.372229+00:00
-- url     : https://prove2.me/theorems/1fc3aa7f-2bb4-4bba-bf81-82e398236ba2
-- title:
--   Cone Euler Gen: integral of components
-- statement:
--   The Cone Euler Gen construction uses the integral of components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralOfComponents.lean#L10-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralOfComponents.lean#L10-L32

import Mathlib
import Definitions.hex_5d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSec
import Definitions.hex_65.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConeEulerGen
open MeasureTheory Filter Topology

theorem GlobalTheory.ConeEulerGen.integral_of_components {G A : Type} {ι : Type} [Fintype ι] {B : ι → Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] [∀ i, Group (B i)] [∀ i, TopologicalSpace (B i)] [∀ i, IsTopologicalGroup (B i)]
    [∀ i, LocallyCompactSpace (B i)] [∀ i, SecondCountableTopology (B i)] [∀ i, T2Space (B i)]
    [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)]
    (μ : Measure G) [μ.IsHaarMeasure] (μA : Measure A) [μA.IsHaarMeasure] (μB : ∀ i, Measure (B i))
    [∀ i, (μB i).IsHaarMeasure]
    (πA : G →* A) (hπA : Continuous πA) (πB : ∀ i, G →* B i) (hπB : ∀ i, Continuous (πB i))
    (jA : A → G) (hjA : Continuous jA) (jB : ∀ i, B i → G) (hjB : ∀ i, Continuous (jB i))
    (hAA : ∀ a, πA (jA a) = a) (hAB : ∀ i b, πA (jB i b) = 1) (hBA : ∀ i a, πB i (jA a) = 1)
    (hBB : ∀ i b, πB i (jB i b) = b) (hBB' : ∀ i i' b, i' ≠ i → πB i (jB i' b) = 1)
    (R : G → ℂ) (hRA : ∀ a x, R (jA a * x) = R x) (hRB : ∀ i b x, R (jB i b * x) = R x) :
    ∃ c : ℂ, ∀ (f : A → ℂ) (g : ∀ i, B i → ℂ),
      ∫ x, f (πA x) * (∏ i, g i (πB i x)) * R x ∂μ = c * ((∫ a, f a ∂μA) * ∏ i, ∫ b, g i b ∂μB i) := by sorry
