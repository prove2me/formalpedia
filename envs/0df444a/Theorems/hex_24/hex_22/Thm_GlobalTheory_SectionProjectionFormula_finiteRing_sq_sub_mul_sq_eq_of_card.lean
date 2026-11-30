-- Prove2me | Theorems.hex_24.hex_22.Thm_GlobalTheory_SectionProjectionFormula_finiteRing_sq_sub_mul_sq_eq_of_card
-- name    : GlobalTheory.SectionProjectionFormula.finiteRing_sq_sub_mul_sq_eq_of_card
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:05:01.577265+00:00
-- url     : https://prove2.me/theorems/24227d52-f3e7-4894-a6c0-fe9104872345
-- title:
--   Section Projection Formula: finite Ring sq sub mul sq eq of card
-- statement:
--   The Section Projection Formula construction uses the finite Ring sq sub mul sq eq of card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSec.lean#L83-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSec.lean#L83-L224

import Mathlib
import Definitions.hex_5d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Topology
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.SectionProjectionFormula
variable {ι : Type} [Fintype ι] {A : Type} {B : ι → Type} {G : Type}
  [Group G] [Group A] [∀ i, Group (B i)]

theorem GlobalTheory.SectionProjectionFormula.finiteRing_sq_sub_mul_sq_eq_of_card {G A ι : Type} [Fintype ι] {B : ι → Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A] [MeasurableSpace A]
    [BorelSpace A] [(i : ι) → Group (B i)] [(i : ι) → TopologicalSpace (B i)]
    [∀ (i : ι), IsTopologicalGroup (B i)] [∀ (i : ι), LocallyCompactSpace (B i)]
    [∀ (i : ι), SecondCountableTopology (B i)] [∀ (i : ι), T2Space (B i)]
    [(i : ι) → MeasurableSpace (B i)] [∀ (i : ι), BorelSpace (B i)]
    (μ : Measure G) [IsHaarMeasure μ] (μA : Measure A) [IsHaarMeasure μA]
    (μB : (i : ι) → Measure (B i)) [∀ (i : ι), IsHaarMeasure (μB i)]
    (πA : G →* A) (hπA : Continuous (⇑πA : G → A)) (πB : (i : ι) → G →* B i)
    (hπB : ∀ (i : ι), Continuous (⇑(πB i) : G → B i))
    (jA : A → G) (hjA : Continuous jA) (jB : (i : ι) → B i → G) (hjB : ∀ (i : ι), Continuous (jB i))
    (h1 : ∀ (a : A), (πA : G → A) (jA a) = a)
    (h2 : ∀ (i : ι) (b : B i), (πA : G → A) (jB i b) = (1 : A))
    (h3 : ∀ (i : ι) (a : A), (πB i : G → B i) (jA a) = (1 : B i))
    (h4 : ∀ (i : ι) (b : B i), (πB i : G → B i) (jB i b) = b)
    (h5 : ∀ (i i' : ι) (b : B i'), i' ≠ i → (πB i : G → B i) (jB i' b) = (1 : B i))
    (R : G → ℂ) (hRA : ∀ (a : A) (x : G), R (jA a * x) = R x)
    (hRB : ∀ (i : ι) (b : B i) (x : G), R (jB i b * x) = R x) :
    ∃ (c : ℂ), ∀ (f : A → ℂ) (g : (i : ι) → B i → ℂ),
      ∫ (x : G), (f ((πA : G → A) x) * ∏ i : ι, g i ((πB i : G → B i) x)) * R x ∂μ =
        c * ((∫ (a : A), f a ∂μA) * ∏ i : ι, ∫ (b : B i), g i b ∂μB i) := by sorry
