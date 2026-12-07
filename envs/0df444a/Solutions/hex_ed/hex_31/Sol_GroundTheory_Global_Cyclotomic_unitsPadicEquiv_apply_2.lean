-- Prove2me | solution 2 for GroundTheory.Global.Cyclotomic.unitsPadicEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:46:25.448757+00:00
-- url     : https://prove2.me/submissions/a9e7c768-e99c-4aa2-ba71-4287952718b4

import Mathlib
import Definitions.hex_41.hex_cb.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Character
import Definitions.hex_44.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ContinuousToZModPow
import Definitions.hex_75.hex_5d.Def_GroundTheory_GlobalFields_CyclotomicCharacters_ProfinitePadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open scoped GroundTheory.LocalField.Abstract
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Cyclotomic
open GroundTheory.LocalField.Abstract
theorem solution (u : ℤ̂ˣ) (q : Nat.Primes) :
    unitsPadicEquiv u q = Units.map (toPadicInt q).toMonoidHom u := by 
  rfl
