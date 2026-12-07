-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_8_v3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T13:29:34.081528+00:00
-- url     : https://prove2.me/submissions/f5604c5f-dda9-41b9-ae50-2b78e3672830

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_e2.hex_29.Thm_Kyprianou_Ch10_Grey_grey_actual_extinction_probability_formula
import Theorems.hex_1c.hex_d2.Thm_Kyprianou_Ch10_result_10_6_v2

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction extinctionProbability MechanismGrows GreyAtInfinity)
-- CARD-PREAMBLE-END

/-- The third revision of the Corollary 10.8 obligation: the published Proved content of the
    extinction probability formula and of the supercriticality dichotomy, in the extinction
    reading of the event. The first revision (result_10_8_v2) also asks for the bounded
    supremum scale ratio, which the platform refutes. -/
theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasPathMarkov Y → HasCadlagPaths Y → HasIdentifiedMechanism Y T →
      T.killing = 0 → MechanismGrows T → GreyAtInfinity T →
      (∀ x : Time, 0 < x →
        Y.law x {ω | extinction Y ω < ⊤} =
          Immigration.expNegExtended ((Progeny.rightmostRoot (Mechanism.psi T)) * (x : Mass))) ∧
      ((∃ x : Time, 0 < x ∧ Y.law x {ω | extinction Y ω < ⊤} < 1) ↔
        SupercriticalMechanism (Mechanism.psi T)) ∧
      (SupercriticalMechanism (Mechanism.psi T) →
        ∀ x : Time, 0 < x → Y.law x {ω | extinction Y ω < ⊤} < 1) := by
  intro Ω m Y T hM hCd hY hk hg hG
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simpa [extinctionProbability] using
      (Kyprianou.Ch10.Grey.grey_actual_extinction_probability_formula
        Y T hM hCd hY hk hg hG x)
  · simpa [extinctionProbability] using
      (Kyprianou.Ch10.result_10_6_v2 Ω m Y T hM hCd hY hk hg hG).1
  · simpa [extinctionProbability] using
      (Kyprianou.Ch10.result_10_6_v2 Ω m Y T hM hCd hY hk hg hG).2
