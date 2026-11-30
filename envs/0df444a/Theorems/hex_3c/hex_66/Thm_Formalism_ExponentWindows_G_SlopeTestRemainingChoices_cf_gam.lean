-- Prove2me | Theorems.hex_3c.hex_66.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_gam
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.cf_gam
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:26:24.34362+00:00
-- url     : https://prove2.me/theorems/3c66d209-eb64-5f31-b5f1-a62e0c9adc2f
-- title:
--   Slope Test Remaining Choices: cf gam
-- statement:
--   The Slope Test Remaining Choices construction uses the cf gam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L369-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L369-L370

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.cf_gam (Lev : Level LL Ks Δ) (f : Amb LL Ks D) (i : ℤ) :
    cf (Lev.γ f) i = Ti Lev D i (cf f i) := by sorry
