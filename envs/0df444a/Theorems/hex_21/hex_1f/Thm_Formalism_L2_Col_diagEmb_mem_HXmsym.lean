-- Prove2me | Theorems.hex_21.hex_1f.Thm_Formalism_L2_Col_diagEmb_mem_HXmsym
-- name    : Formalism.L2.Col.diagEmb_mem_HXmsym
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:19:21.235809+00:00
-- url     : https://prove2.me/theorems/211fdd16-87e6-5bfb-9be1-8575f3d20b6c
-- title:
--   Col: diag Emb mem HXmsym
-- statement:
--   The Col construction uses the diag Emb mem HXmsym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymExt.lean#L31-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymExt.lean#L31-L61

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_7c.hex_3a.Def_Formalism_LocalToGlobal_Columns_RecLevelSymExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions (Ranks)
variable {κ : Type} [CommRing κ]

theorem Formalism.L2.Col.diagEmb_mem_HXmsym {n' k r t m rS : ℕ} (hn : n' = r + m * t) (hr : r ≤ n') (hrN : r ≤ n' + 1) (g : GL (Fin n') κ)
    (hg : g ∈ HJsym κ n' k r t m rS hr) : diagEmb κ (Nat.le_succ n') g ∈ HXmsym κ (n' + 1) k r t m rS hrN := by sorry
