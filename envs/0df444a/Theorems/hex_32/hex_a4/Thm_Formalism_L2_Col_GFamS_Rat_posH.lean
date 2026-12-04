-- Prove2me | Theorems.hex_32.hex_a4.Thm_Formalism_L2_Col_GFamS_Rat_posH
-- name    : Formalism.L2.Col.GFamS.Rat.posH
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:05:14.231095+00:00
-- url     : https://prove2.me/theorems/32a4ce6e-078e-5ab6-94b8-4f2419ba067e
-- title:
--   Rat: pos H
-- statement:
--   The Rat construction uses the pos H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L279-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L279-L282

import Mathlib
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_31.hex_37.Def_Formalism_LocalToGlobal_Columns_GFamS
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Theorems.hex_11.hex_f1.Thm_Formalism_L2_Col_GSD_Rat_posH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFamS K)
variable {F}
variable (F)
variable {F}
variable (F)
variable {F}

theorem Formalism.L2.Col.GFamS.Rat.posH (R : F.Rat) (h : F.Ok) : F.PosH h := by sorry
