-- Prove2me | solution 1 for UpperTheory.V.Bern.b_lprim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:04.401171+00:00
-- url     : https://prove2.me/submissions/3b6f6a0b-b86f-4bbd-b697-71849b32d2be

import Mathlib
import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
import Definitions.hex_3d.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_BLval
import Definitions.hex_fa.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_BLprim
import Theorems.hex_da.hex_60.Thm_UpperTheory_V_Bern_b_lval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern
namespace UpperTheory.V.Bern
theorem _root_.solution :
    ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (k : ℕ), 1 ≤ k → χ.LFunction (1 - k) = -genB k χ / k ∧ Lprim χ (1 - k) = -Bprim k χ / k := by
  intro N _ χ k hk
  refine ⟨UpperTheory.V.Bern.b_lval χ k hk, ?_⟩
  unfold UpperTheory.V.Bern.Lprim UpperTheory.V.Bern.Bprim
  haveI : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  exact UpperTheory.V.Bern.b_lval _ k hk
end UpperTheory.V.Bern
