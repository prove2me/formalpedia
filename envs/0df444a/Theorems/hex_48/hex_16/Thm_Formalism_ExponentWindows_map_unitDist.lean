-- Prove2me | Theorems.hex_48.hex_16.Thm_Formalism_ExponentWindows_map_unitDist
-- name    : Formalism.ExponentWindows.map_unitDist
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:51:17.628853+00:00
-- url     : https://prove2.me/theorems/4816f22b-8dc8-5b1f-9e60-fe248f89796e
-- title:
--   Exponent Windows: map unit Dist
-- statement:
--   The Exponent Windows construction uses the map unit Dist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/DUConst.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/DUConst.lean#L27-L32

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_53.hex_4d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DUConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O]

theorem Formalism.ExponentWindows.map_unitDist (ϖ : O) (d : ℕ) (p : PowerSeries O) (hp : UnitDist ϖ d p) :
    ∃ U : PowerSeries (O ⧸ Ideal.span {ϖ}), IsUnit U ∧
      PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) p = U * X ^ d := by sorry
