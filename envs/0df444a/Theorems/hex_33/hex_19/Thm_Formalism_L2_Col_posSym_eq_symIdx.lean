-- Prove2me | Theorems.hex_33.hex_19.Thm_Formalism_L2_Col_posSym_eq_symIdx
-- name    : Formalism.L2.Col.posSym_eq_symIdx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:49:14.410065+00:00
-- url     : https://prove2.me/theorems/33190a88-6b68-5715-b74f-1789278b7a21
-- title:
--   Col: pos Sym eq sym Idx
-- statement:
--   The Col construction uses the pos Sym eq sym Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L30-L32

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

theorem Formalism.L2.Col.posSym_eq_symIdx (k rS x : ℕ) : Formalism.L2.Forms.posSym k rS x = symIdx k rS x := by sorry
