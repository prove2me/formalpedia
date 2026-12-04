-- Prove2me | Theorems.hex_37.hex_17.Thm_simpleLocalTimePoissonRealizationV10
-- name    : simpleLocalTimePoissonRealizationV10
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:25:57.609166+00:00
-- url     : https://prove2.me/theorems/37176339-b0ab-51c8-87a0-10d75fa159eb
-- title:
--   A simple, explicitly atomic marked Poisson random measure on positive local time
-- statement:
--   For every nonempty measurable mark space and sigma-finite mark intensity, there exists a probability space and a measurable Poisson random measure with product intensity Lebesgue local time times the mark intensity. Almost surely the entire random measure is the sum over a countable set of atoms, all with positive, pairwise distinct time labels. No standard Borel hypothesis on the mark space is needed.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15; Chapter 2 Poisson point family construction

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure
import Mathlib.Logic.Equiv.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_c2.hex_ed.Thm_Kyprianou_Ch02_pointFamilyFinitePRMCoreCh02V1
import Theorems.hex_f8.hex_ff.Thm_Kyprianou_Ch02_pointFamilyPRMResidualV3
import Theorems.hex_04.hex_6c.Thm_ProbabilityTheory_exists_isPoissonPointFamily
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem simpleLocalTimePoissonRealizationV10
    (E : Type) [MeasurableSpace E] [Nonempty E] (ν : Measure E) [SigmaFinite ν] :
    let τ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))
    ∃ (Ω : Type) (measΩ : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := measΩ
      ∃ (P : Measure Ω) (probP : IsProbabilityMeasure P),
        letI : IsProbabilityMeasure P := probP
        ∃ N : Ω → Measure (NNReal × E), Measurable N ∧
          Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P (τ.prod ν) N ∧
          ∀ᵐ w ∂P, ∃ A : Set (NNReal × E),
            A.Countable ∧ (∀ a ∈ A, 0 < a.1) ∧
            (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
            N w = Measure.sum (fun a : A => Measure.dirac a.val) := by sorry
