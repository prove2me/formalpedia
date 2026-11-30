-- Prove2me | Theorems.hex_47.hex_2f.Thm_Formalism_ExponentWindows_linExt_levelRel
-- name    : Formalism.ExponentWindows.linExt_levelRel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:32:28.247964+00:00
-- url     : https://prove2.me/theorems/472f4f34-5cb4-5a22-9c64-713843f868c0
-- title:
--   Exponent Windows: lin Ext level Rel
-- statement:
--   The Exponent Windows construction uses the lin Ext level Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L459-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L459-L464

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}

theorem Formalism.ExponentWindows.linExt_levelRel (g : (Fin r → O) →ₗ[O] O) (ϖ : O) (N k : ℕ) (y : Fin r → PowerSeries O)
    (L : PowerSeries O) (d : Fin r → O) :
    linExt g (C (ϖ ^ N) • (C (ϖ ^ k) • y - L • cst d)) =
      C (ϖ ^ N) * (C (ϖ ^ k) * linExt g y - L * C (g d)) := by sorry
