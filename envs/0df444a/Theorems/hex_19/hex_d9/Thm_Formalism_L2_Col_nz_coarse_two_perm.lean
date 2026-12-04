-- Prove2me | Theorems.hex_19.hex_d9.Thm_Formalism_L2_Col_nz_coarse_two_perm
-- name    : Formalism.L2.Col.nz_coarse_two_perm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:53:33.647316+00:00
-- url     : https://prove2.me/theorems/19d944ff-f49f-52b3-81a8-e86ab48f8007
-- title:
--   Col: nz coarse two perm
-- statement:
--   The Col construction uses the nz coarse two perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L87-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L87-L93

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {n : ℕ}
variable {κ K : Type} [CommRing κ] [Field K]

theorem Formalism.L2.Col.nz_coarse_two_perm {a b : ℕ} (hn : n ≤ a + b) (s : Equiv.Perm (Fin n)) (hfix : ∀ x : Fin n, x.val < a → s x = x)
    (x : Fin n) : coarse a [b] (s x).val = coarse a [b] x.val := by sorry
