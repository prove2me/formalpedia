-- Prove2me | Theorems.hex_46.hex_68.Thm_Formalism_MainNotions_DIV_Cons_iE_injective
-- name    : Formalism.MainNotions.DIV.Cons.iE_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:43:35.695346+00:00
-- url     : https://prove2.me/theorems/46687288-5bdd-5f33-a030-384de7f10539
-- title:
--   Cons: i E injective
-- statement:
--   The Cons construction uses the i E injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AbelianOpenPart/OEOsInjective.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AbelianOpenPart/OEOsInjective.lean#L37-L38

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

theorem Formalism.MainNotions.DIV.Cons.iE_injective (B : WeightFamilies.Prov D) : Function.Injective (iE D hinj B) := by sorry
