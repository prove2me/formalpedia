-- Prove2me | Theorems.hex_34.hex_e9.Thm_LeanNeuro_Observation_no_history_decoder_of_indistinguishable
-- name    : LeanNeuro.Observation.no_history_decoder_of_indistinguishable
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:42:15.480089+00:00
-- url     : https://prove2.me/theorems/34e998ca-3045-588e-bf77-f38093337a67
-- title:
--   A universal trace collision precludes exact state recovery by a fixed experiment
-- statement:
--   Consider a deterministic discrete-time system with a specified observation. If two distinct initial states produce identical complete observation traces under every common finite input word, then for any fixed finite input word $u$ there is no decoder $D$ satisfying
--
--   $$D(\mathrm{trace}(x,u))=x\qquad\text{for all initial states }x.$$
--
--   This is a limit on exact recovery from the chosen observable in fixed nonadaptive experiments, not a claim about empirical predictability.
-- source:
--   https://github.com/yasufumi-nakata/LeanNeuro/blob/aad22db00bf62187b5485c3b6ce523c950db1301/LeanNeuro/Observation/Identifiability.lean#L82-L88

import Definitions.hex_06.hex_cf.Def_LeanNeuro_EmulationModels

namespace LeanNeuro.Observation
universe u v w
variable {State : Type u} {Observation : Type v}

theorem no_history_decoder_of_indistinguishable
    {Input : Type v} {Output : Type w}
    (system : Dynamics.DiscreteSystem State Input Output)
    (left right : State) (different : left ≠ right)
    (same : system.Indistinguishable left right) (inputs : List Input) :
    ¬ ∃ decode : List Output → State,
      ExactDecoder (fun state => system.trace state inputs) decode := by sorry
end LeanNeuro.Observation
