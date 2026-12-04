-- Prove2me | Theorems.hex_33.hex_0e.Thm_Formalism_L2_Col_HJsym_eq_JSymG
-- name    : Formalism.L2.Col.HJsym_eq_JSymG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:49:32.456345+00:00
-- url     : https://prove2.me/theorems/330ea8e1-24ad-5e5c-a02a-0142962b03e7
-- title:
--   Col: HJsym eq JSym G
-- statement:
--   The Col construction uses the HJsym eq JSym G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L161-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L161-L173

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

theorem Formalism.L2.Col.HJsym_eq_JSymG {κ : Type} [Field κ] {n k rS t j : ℕ} (ht : 0 < t) (hn : n ≤ k + 2 * rS + 1 + j * t + 1)
    (h : k + 2 * rS + 1 ≤ n) :
    HJsym κ n k (k + 2 * rS + 1) t j rS h = Formalism.L2.Forms.JSymG (κ := κ) (n := n) k rS t false := by sorry
