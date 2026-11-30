-- Prove2me | Theorems.hex_2f.hex_20.Thm_Formalism_ExponentWindows_map_distinguished_eq_X_pow
-- name    : Formalism.ExponentWindows.map_distinguished_eq_X_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:03:14.422155+00:00
-- url     : https://prove2.me/theorems/2f204bfd-dd22-46f4-9a6c-cd1daff0485b
-- title:
--   Exponent Windows: map distinguished eq X pow
-- statement:
--   The Exponent Windows construction uses the map distinguished eq X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/DUConst.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/DUConst.lean#L15-L25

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

theorem Formalism.ExponentWindows.map_distinguished_eq_X_pow (ϖ : O) (E : Polynomial O)
    (hE : E.IsDistinguishedAt (Ideal.span {ϖ})) :
    PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) (E : PowerSeries O) =
      X ^ E.natDegree := by sorry
