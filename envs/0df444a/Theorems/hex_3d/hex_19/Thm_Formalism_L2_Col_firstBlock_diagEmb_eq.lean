-- Prove2me | Theorems.hex_3d.hex_19.Thm_Formalism_L2_Col_firstBlock_diagEmb_eq
-- name    : Formalism.L2.Col.firstBlock_diagEmb_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:02:35.770806+00:00
-- url     : https://prove2.me/theorems/3d19a09b-2ba6-54f7-b004-c4300913e9e0
-- title:
--   Col: first Block diag Emb eq
-- statement:
--   The Col construction uses the first Block diag Emb eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L403-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L403-L410

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_39.hex_97.Thm_Formalism_L2_Col_diagEmb_mem_blockUT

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
variable {κ K : Type} [CommRing κ] [Field K] {n r : ℕ}

theorem Formalism.L2.Col.firstBlock_diagEmb_eq (h : r ≤ n) (bl : List ℕ) (g : GL (Fin r) κ) :
    blk0 n κ h bl ⟨diagEmb κ h g, diagEmb_mem_blockUT h bl g⟩ = g := by sorry
