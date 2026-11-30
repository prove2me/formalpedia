-- Prove2me | solution 1 for Formalism.L2.SG.PtCell.eq_self_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:49:34.86976+00:00
-- url     : https://prove2.me/submissions/d5c90ae3-9ae3-4f23-8a94-6236ff71aeb1

import Mathlib
import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_f4.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpUMul
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PtCell
open Matrix
variable {K : Type*} [Field K] {N : ℕ}
namespace Formalism.L2.SG.PtCell
theorem _root_.solution {f : Fin N → Fin N} (hf : Function.Injective f) (hle : ∀ a, f a ≤ a) (a : Fin N) : f a = a := by
  suffices h : ∀ n (a : Fin N), a.val = n → f a = a from h _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha
    rcases (hle a).lt_or_eq with hlt | heq
    · exfalso
      have h1 : f (f a) = f a := ih (f a).val (by rw [← ha]; exact hlt) (f a) rfl
      exact (ne_of_lt hlt) (hf h1)
    · exact heq
end Formalism.L2.SG.PtCell
