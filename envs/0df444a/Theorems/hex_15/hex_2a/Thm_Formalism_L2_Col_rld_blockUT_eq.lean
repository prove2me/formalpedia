-- Prove2me | Theorems.hex_15.hex_2a.Thm_Formalism_L2_Col_rld_blockUT_eq
-- name    : Formalism.L2.Col.rld_blockUT_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:19:20.300877+00:00
-- url     : https://prove2.me/theorems/152aede0-020a-55e4-bff9-74c75a12cd4d
-- title:
--   Col: rld block UT eq
-- statement:
--   The Col construction uses the rld block UT eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelDiv.lean#L78-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelDiv.lean#L78-L83

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {κ : Type} [CommRing κ] {n r : ℕ}

theorem Formalism.L2.Col.rld_blockUT_eq {t s : ℕ} (ht : 0 < t) (hn : n = r + s * t) :
    blockUT n κ r (List.replicate s t) = Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blkOf r t) := by sorry
