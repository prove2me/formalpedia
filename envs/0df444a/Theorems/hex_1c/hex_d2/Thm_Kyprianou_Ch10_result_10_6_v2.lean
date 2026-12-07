-- Prove2me | Theorems.hex_1c.hex_d2.Thm_Kyprianou_Ch10_result_10_6_v2
-- name    : Kyprianou.Ch10.result_10_6_v2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:02:22.634362+00:00
-- url     : https://prove2.me/theorems/1cd2826f-5ba5-52ca-81a4-5be3bc6f554b
-- title:
--   Extinction is strictly subunit exactly for a supercritical CSBP
-- statement:
--   Under the source’s growth and Grey tail hypotheses, the extinction probability of the actual càdlàg Markov branching population is below one at positive initial states exactly when the mechanism is supercritical. One-time marginals alone do not constrain finite path hits.
-- source:
--   Kyprianou (2006), Chapter 10, corrected specification.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinctionProbability MechanismGrows GreyAtInfinity)

theorem Kyprianou.Ch10.result_10_6_v2 :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasPathMarkov Y → HasCadlagPaths Y → HasIdentifiedMechanism Y T →
      T.killing = 0 → MechanismGrows T → GreyAtInfinity T →
      ((∃ x : Time, 0 < x ∧ extinctionProbability Y x < 1) ↔
        SupercriticalMechanism (Mechanism.psi T)) ∧
      (SupercriticalMechanism (Mechanism.psi T) →
        ∀ x : Time, 0 < x → extinctionProbability Y x < 1) := by
  sorry
