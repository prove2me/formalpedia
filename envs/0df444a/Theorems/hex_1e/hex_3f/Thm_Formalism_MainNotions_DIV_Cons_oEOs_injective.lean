-- Prove2me | Theorems.hex_1e.hex_3f.Thm_Formalism_MainNotions_DIV_Cons_oEOs_injective
-- name    : Formalism.MainNotions.DIV.Cons.oEOs_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:54:18.058413+00:00
-- url     : https://prove2.me/theorems/1e3f74c0-6c0f-4279-896b-49303233248a
-- title:
--   Cons: o EOs injective
-- statement:
--   The Cons construction uses the o EOs injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AbelianOpenPart/OEOsInjective.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AbelianOpenPart/OEOsInjective.lean#L27-L33

import Mathlib
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Cons
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions
variable (D : D7) (hinj : Function.Injective D.what₂.OtoLL)

theorem Formalism.MainNotions.DIV.Cons.oEOs_injective : Function.Injective (oEOs D hinj) := by sorry
