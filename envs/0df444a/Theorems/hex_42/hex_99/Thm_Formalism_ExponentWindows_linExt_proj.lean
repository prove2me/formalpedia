-- Prove2me | Theorems.hex_42.hex_99.Thm_Formalism_ExponentWindows_linExt_proj
-- name    : Formalism.ExponentWindows.linExt_proj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:33:13.25479+00:00
-- url     : https://prove2.me/theorems/4299e0ec-a3be-4ce4-a61b-1278780c926f
-- title:
--   Exponent Windows: lin Ext proj
-- statement:
--   The Exponent Windows construction uses the lin Ext proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L241-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L241-L248

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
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
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}

theorem Formalism.ExponentWindows.linExt_proj (u : Fin r → PowerSeries O) (j : Fin r) :
    linExt (LinearMap.proj j : (Fin r → O) →ₗ[O] O) u = u j := by sorry
