-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.Ti_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:19:46.96963+00:00
-- url     : https://prove2.me/submissions/892d1d82-9ba6-47cc-896b-574a1f6405a1

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_3a.hex_9b.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_tD_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (Lev : Level LL Ks Δ) (N : ℕ) (h : ∀ x : Ks, (⇑Lev.σ)^[N] x = x) (i : ℤ) :
    Ti Lev D i ^ N =
      algebraMap LL (Module.End LL (Ks ⊗[LL] D)) ((Lev.u ^ (i * (N : ℤ)) : LLˣ) : LL) := by
  rw [Ti, smul_pow, tD_pow Lev.σ N h, Algebra.algebraMap_eq_smul_one]
  congr 1
  rw [zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
