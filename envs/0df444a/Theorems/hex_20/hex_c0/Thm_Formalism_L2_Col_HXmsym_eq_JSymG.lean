-- Prove2me | Theorems.hex_20.hex_c0.Thm_Formalism_L2_Col_HXmsym_eq_JSymG
-- name    : Formalism.L2.Col.HXmsym_eq_JSymG
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:09:22.506966+00:00
-- url     : https://prove2.me/theorems/20c0af8a-709b-5190-9b4d-9addce1e333f
-- title:
--   Col: HXmsym eq JSym G
-- statement:
--   The Col construction uses the HXmsym eq JSym G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L175-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L175-L187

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

theorem Formalism.L2.Col.HXmsym_eq_JSymG {κ : Type} [Field κ] {n k rS t m : ℕ} (ht : 0 < t) (hn : n = k + 2 * rS + 1 + m * t + 1)
    (h : k + 2 * rS + 1 ≤ n) :
    HXmsym κ n k (k + 2 * rS + 1) t m rS h = Formalism.L2.Forms.JSymG (κ := κ) (n := n) k rS t true := by sorry
