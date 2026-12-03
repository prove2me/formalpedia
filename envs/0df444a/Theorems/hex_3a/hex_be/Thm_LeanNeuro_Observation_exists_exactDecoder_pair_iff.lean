-- Prove2me | Theorems.hex_3a.hex_be.Thm_LeanNeuro_Observation_exists_exactDecoder_pair_iff
-- name    : LeanNeuro.Observation.exists_exactDecoder_pair_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:42:15.490811+00:00
-- url     : https://prove2.me/theorems/3abe8dc4-905f-5bbe-addb-75d1b8fb5352
-- title:
--   When do two noiseless measurements jointly determine the state?
-- statement:
--   Let the state space be nonempty, and let $f$ and $g$ be two noiseless measurements on the same state. A single decoder that recovers every state from $(f(x),g(x))$ exists precisely when
--
--   $$f(x)=f(y)\text{ and }g(x)=g(y)\;\Longrightarrow\; x=y\quad\text{for all }x,y.$$
--
--   The condition isolates what a second measurement must distinguish beyond the first. It does not guarantee a computable inverse, noise tolerance, or actual neural identifiability.
-- source:
--   https://github.com/yasufumi-nakata/LeanNeuro/blob/aad22db00bf62187b5485c3b6ce523c950db1301/LeanNeuro/Observation/Identifiability.lean#L66-L69

import Definitions.hex_06.hex_cf.Def_LeanNeuro_EmulationModels

namespace LeanNeuro.Observation
universe u v w
variable {State : Type u} {Observation : Type v}

theorem exists_exactDecoder_pair_iff [Nonempty State] {Extra : Type w}
    (first : State → Observation) (second : State → Extra) :
    (∃ decode, ExactDecoder (fun s => (first s, second s)) decode) ↔
      ∀ x y, first x = first y → second x = second y → x = y := by sorry
end LeanNeuro.Observation
