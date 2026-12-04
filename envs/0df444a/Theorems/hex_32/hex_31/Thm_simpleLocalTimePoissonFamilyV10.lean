-- Prove2me | Theorems.hex_32.hex_31.Thm_simpleLocalTimePoissonFamilyV10
-- name    : simpleLocalTimePoissonFamilyV10
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:28:28.511255+00:00
-- url     : https://prove2.me/theorems/323197b1-64db-546e-a7eb-5a3c0599d840
-- title:
--   A simple marked local-time Poisson realization retaining independent counts and mark coordinates
-- statement:
--   Construct independent Poisson piece counts and mark coordinates for a sigma-finite marked local-time intensity, on a common probability space. Their concrete random measure is a measurable Chapter 2 Poisson measure and is almost surely a countable sum of atoms with positive and pairwise distinct time labels. The coordinate family is explicitly retained, so all independence and restriction theorems for that family apply on the very same probability space.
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

theorem simpleLocalTimePoissonFamilyV10
    (E : Type) [MeasurableSpace E] [Nonempty E] (ν : Measure E) [SigmaFinite ν] :
    let τ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))
    ∃ (sf : SigmaFinite τ),
      letI : SigmaFinite τ := sf
      ∃ (Ω : Type) (measΩ : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := measΩ
        ∃ (P : Measure Ω) (probP : IsProbabilityMeasure P),
          letI : IsProbabilityMeasure P := probP
          ∃ (K : ℕ → Ω → ℕ) (Y : ℕ → ℕ → Ω → NNReal × E),
            let N := poissonRandomMeasure K Y
            IsPoissonPointFamily K Y (τ.prod ν) P ∧ Measurable N ∧
            Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P (τ.prod ν) N ∧
            ∀ᵐ w ∂P, ∃ A : Set (NNReal × E),
              A.Countable ∧ (∀ a ∈ A, 0 < a.1) ∧
              (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
              N w = Measure.sum (fun a : A => Measure.dirac a.val) := by sorry
