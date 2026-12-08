-- Prove2me | Theorems.hex_3d.hex_94.Thm_Formalism_L2_Col_symX_padM_eq
-- name    : Formalism.L2.Col.symX_padM_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:19:21.427616+00:00
-- url     : https://prove2.me/theorems/3d94c760-3435-5c49-b364-432c0ac1e392
-- title:
--   Col: sym X pad M eq
-- statement:
--   The Col construction uses the sym X pad M eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymExt.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymExt.lean#L16-L29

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

theorem Formalism.L2.Col.symX_padM_eq {n : ℕ} (h : GL (Fin n) κ) : Units.map (padM κ n) h = diagEmb κ (Nat.le_succ n) h := by sorry
