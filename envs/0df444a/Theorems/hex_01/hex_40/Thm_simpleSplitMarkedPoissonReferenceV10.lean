-- Prove2me | Theorems.hex_01.hex_40.Thm_simpleSplitMarkedPoissonReferenceV10
-- name    : simpleSplitMarkedPoissonReferenceV10
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T12:11:49.515697+00:00
-- url     : https://prove2.me/theorems/014034f4-97b9-5741-bf2c-683ed6bd0007
-- title:
--   Joint marked Poisson model for independent finite-excursion and lethal excursion configurations
-- statement:
--   Given a sigma-finite finite-excursion intensity and a finite lethal intensity supported on disjoint mark regions, construct one simple marked Poisson process on positive local time. Its restrictions are independent Poisson processes with the specified intensities. Their sample configurations have distinct positive labels and countable atom representations; the lethal configuration has finitely many atoms in each bounded time interval.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15; Chapter 2 Poisson point family construction

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem simpleSplitMarkedPoissonReferenceV10
    (E : Type) [MeasurableSpace E] [Nonempty E]
    (νf νi : Measure E) [SigmaFinite νf] [IsFiniteMeasure νi]
    (I : Set E) (hI : MeasurableSet I) (hf : νf I = 0) (hi : νi Iᶜ = 0) :
    let τ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))
    ∃ (sf : SigmaFinite τ),
      letI : SigmaFinite τ := sf
      ∃ (W : Type) (measW : MeasurableSpace W),
        letI : MeasurableSpace W := measW
        ∃ (R : Measure W) (pr : IsProbabilityMeasure R),
          letI : IsProbabilityMeasure R := pr
          ∃ N : W → Measure (NNReal × E),
            let F := fun w => (N w).restrict (Prod.snd ⁻¹' Iᶜ)
            let K := fun w => (N w).restrict (Prod.snd ⁻¹' I)
            Measurable N ∧ Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 R (τ.prod (νf+νi)) N ∧
            Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 R (τ.prod νf) F ∧
            Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 R (τ.prod νi) K ∧
            Measure.map (fun w => (F w,K w)) R = (Measure.map F R).prod (Measure.map K R) ∧
            (∀ᵐ w ∂ R, ∃ A : Set (NNReal × E), A.Countable ∧ (∀ a ∈ A, 0 < a.1) ∧
              (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧ N w = Measure.sum (fun a : A => Measure.dirac a.val)) ∧
            (∀ᵐ w ∂ R, ∃ A : Set (NNReal × E), (∀ a ∈ A, 0 < a.1) ∧ Set.InjOn Prod.fst A ∧
              F w = Measure.sum (fun a : A => Measure.dirac a.val)) ∧
            (∀ᵐ w ∂ R, ∃ A : Set (NNReal × E), (∀ a ∈ A, 0 < a.1 ∧ a.2 ∈ I) ∧
              (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧ (∀ s : NNReal, {a ∈ A | a.1 ≤ s}.Finite) ∧
              K w = Measure.sum (fun a : A => Measure.dirac a.val)) := by sorry
