-- Prove2me | Theorems.hex_24.hex_3b.Thm_Formalism_L2_Col_GSD_orbFun_mem
-- name    : Formalism.L2.Col.GSD.orbFun_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:43:47.433648+00:00
-- url     : https://prove2.me/theorems/243b39cc-6834-5cd6-9952-c2833bb87b83
-- title:
--   GSD: orb Fun mem
-- statement:
--   The GSD construction uses the orb Fun mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsRank.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsRank.lean#L35-L44

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
variable {S}

theorem Formalism.L2.Col.GSD.orbFun_mem {d : S.D} {v : S.V} (hv : ∀ g : S.G, g • d = d → S.ρ g v = v) : S.orbFun d v ∈ S.EqFun := by sorry
