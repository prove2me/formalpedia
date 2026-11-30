-- Prove2me | Theorems.hex_36.hex_05.Thm_Formalism_ExponentWindows_G_PT_ofPS_inv_mul
-- name    : Formalism.ExponentWindows.G.PT.ofPS_inv_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:33:49.569651+00:00
-- url     : https://prove2.me/theorems/3605842f-405c-5fa6-95cf-299b67fa6bf6
-- title:
--   PT: of PS inv mul
-- statement:
--   The PT construction uses the of PS inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L1055-L1058
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L1055-L1058

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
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
open Formalism.ExponentWindows.G.PT
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]

theorem Formalism.ExponentWindows.G.PT.ofPS_inv_mul (ε : (PowerSeries Ks)ˣ) :
    HahnSeries.ofPowerSeries ℤ Ks ((ε⁻¹ : (PowerSeries Ks)ˣ) : PowerSeries Ks) *
      HahnSeries.ofPowerSeries ℤ Ks (ε : PowerSeries Ks) = 1 := by sorry
