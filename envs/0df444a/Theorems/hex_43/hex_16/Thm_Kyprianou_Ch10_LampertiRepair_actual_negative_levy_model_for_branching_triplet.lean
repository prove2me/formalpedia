-- Prove2me | Theorems.hex_43.hex_16.Thm_Kyprianou_Ch10_LampertiRepair_actual_negative_levy_model_for_branching_triplet
-- name    : Kyprianou.Ch10.LampertiRepair.actual_negative_levy_model_for_branching_triplet
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:32:33.410978+00:00
-- url     : https://prove2.me/theorems/43163481-61fd-5972-8919-48e9bed0834f
-- title:
--   A genuine reflected spectrally negative driver exists for every branching triplet
-- statement:
--   Use actual Lévy–Khintchine existence and the common all-path spectral version. Its natural filtration and Laplace transform have the precise reflected branching exponent.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_negative_levy_model_for_branching_triplet (T : Mechanism.Parameters) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (F : Filtration Time m)
        (D : AvramDividend.Classical.SpectrallyNegativeLevy P F),
        ∀ q : Time, D.ψ (q : ℝ) = Mechanism.psi T q + (T.killing : ℝ) := by sorry
