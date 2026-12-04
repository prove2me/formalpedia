-- Prove2me | Theorems.hex_14.hex_42.Thm_Formalism_L2_Col_GFamS_isSesq_ipAt
-- name    : Formalism.L2.Col.GFamS.isSesq_ipAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:18:36.527981+00:00
-- url     : https://prove2.me/theorems/144282cf-f837-5a99-9e2e-c869676f042e
-- title:
--   GFam S: is Sesq ip At
-- statement:
--   The GFam S construction uses the is Sesq ip At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L197-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L197-L207

import Mathlib
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_31.hex_37.Def_Formalism_LocalToGlobal_Columns_GFamS
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Theorems.hex_23.hex_d1.Thm_Formalism_L2_Col_GSD_isSesq_ipAt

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

theorem Formalism.L2.Col.GFamS.isSesq_ipAt (h : F.Ok) : IsSesq (fun v (φ ψ : F.Forms) => F.ipAt h v φ ψ) := by sorry
