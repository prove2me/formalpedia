-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.pAct_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:55:24.687063+00:00
-- url     : https://prove2.me/submissions/0ea01a48-bbe0-4224-82fc-dba5dacfae41

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_aa.hex_d8.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_amb_ext
import Theorems.hex_c7.hex_25.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_sub
import Theorems.hex_49.hex_07.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_pAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (Lev : Level LL Ks Δ) (P : Polynomial LL) (f g : Amb LL Ks D) :
    Lev.pAct P (f - g) = Lev.pAct P f - Lev.pAct P g := by
  apply amb_ext
  intro i
  simp only [cf_sub, cf_pAct, map_sub]
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
