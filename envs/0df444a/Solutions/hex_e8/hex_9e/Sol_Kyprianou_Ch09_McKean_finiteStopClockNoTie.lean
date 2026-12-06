-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.finiteStopClockNoTie
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:52:26.651978+00:00
-- url     : https://prove2.me/submissions/67d89fe6-34bf-41c3-815c-4a73daf7f44c

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal
set_option autoImplicit false

/-- An independent clock with no finite atoms does not tie any genuinely
finite value of a measurable extended stop. Both may be infinite. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Measure (WithTop ℝ≥0)) [SFinite M] (τ : Ω → WithTop ℝ≥0)
    (hτ : Measurable τ) (hAtom : ∀ t : ℝ≥0, M {(t : WithTop ℝ≥0)} = 0) :
    ∀ᵐ p : Ω × WithTop ℝ≥0 ∂(P.prod M), τ p.1 = ⊤ ∨ τ p.1 ≠ p.2 := by
  rw [ae_iff]
  let D := {p : Ω × WithTop ℝ≥0 | τ p.1 ≠ ⊤ ∧ τ p.1 = p.2}
  rw [show {p : Ω × WithTop ℝ≥0 | ¬(τ p.1 = ⊤ ∨ τ p.1 ≠ p.2)} = D by ext p; simp [D]]
  have hD : MeasurableSet D :=
    ((measurableSet_singleton _).preimage (hτ.comp measurable_fst)).compl.inter
      (measurableSet_eq_fun (hτ.comp measurable_fst) measurable_snd)
  rw [Measure.prod_apply hD]
  have hd (w : Ω) : M (Prod.mk w ⁻¹' D) = 0 := by
    by_cases hw : τ w = ⊤
    · rw [show Prod.mk w ⁻¹' D = ∅ by ext r; simp [D,hw], measure_empty]
    · rw [show Prod.mk w ⁻¹' D = {τ w} by ext r; simp [D,hw,eq_comm]]
      lift τ w to ℝ≥0 using hw with t
      exact hAtom t
  simp [hd]
