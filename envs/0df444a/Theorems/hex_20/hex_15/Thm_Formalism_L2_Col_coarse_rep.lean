-- Prove2me | Theorems.hex_20.hex_15.Thm_Formalism_L2_Col_coarse_rep
-- name    : Formalism.L2.Col.coarse_rep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:46:25.959147+00:00
-- url     : https://prove2.me/theorems/20159dfb-cd9a-5ea5-b4dd-e805290c4235
-- title:
--   Col: coarse rep
-- statement:
--   The Col construction uses the coarse rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L20-L28

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {κ : Type} [CommRing κ] {k' : Type} [Field k']

theorem Formalism.L2.Col.coarse_rep {r t j x : ℕ} (ht : 0 < t) (hx : x ≤ r + j * t) :
    coarse r (List.replicate j t) x = if x < r then 0 else (x - r) / t + 1 := by sorry
