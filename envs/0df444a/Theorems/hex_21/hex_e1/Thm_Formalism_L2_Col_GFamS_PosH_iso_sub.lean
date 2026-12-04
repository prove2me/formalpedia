-- Prove2me | Theorems.hex_21.hex_e1.Thm_Formalism_L2_Col_GFamS_PosH_iso_sub
-- name    : Formalism.L2.Col.GFamS.PosH.iso_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:17:56.059002+00:00
-- url     : https://prove2.me/theorems/21e1d9d8-7ec5-579c-835c-8abafb48deab
-- title:
--   Pos H: iso sub
-- statement:
--   The Pos H construction uses the iso sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L166-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean#L166-L171

import Mathlib
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_31.hex_37.Def_Formalism_LocalToGlobal_Columns_GFamS
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Theorems.hex_c5.hex_2c.Thm_Formalism_L2_Col_GFam_PosH_iso_sub
import Theorems.hex_83.hex_07.Thm_Formalism_L2_Col_GSD_PosH_iso_sub
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub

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

theorem Formalism.L2.Col.GFamS.PosH.iso_sub {h : F.Ok} (hp : F.PosH h) (L : Submodule (𝓞 K) F.Forms) (U : Submodule K F.Forms) :
    ∃ I : Formalism.L2.GlobalTheoryTheory.HLatOps.Iso (F.subH h U (L.comap (U.subtype.restrictScalars (𝓞 K)))) (sub (F.toH h L) U),
      ∀ x : U, (I.e x : U) = x := by sorry
