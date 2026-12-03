-- Prove2me | Theorems.hex_11.hex_73.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_cm_top
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.cm_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:36:34.268468+00:00
-- url     : https://prove2.me/theorems/1173d62c-0d2a-5f7c-8799-f09b738ecc76
-- title:
--   Symmetric Form Blocks: cm top
-- statement:
--   The Symmetric Form Blocks construction uses the cm top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/DimYOvr.lean#L112-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/DimYOvr.lean#L112-L126

import Definitions.hex_e4.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LettersExt
import Definitions.hex_56.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DimYOvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.cm_top {dl : DCl X} (x : Lv C0 CE1 CE2 X) (i : Fin (X.S C0 CE1 CE2).t)
    (hne : (Wl C0 CE1 CE2 X dl (uTop (X.S C0 CE1 CE2) i)).Nonempty) :
    cm C0 CE1 CE2 X dl x i (topA C0 CE1 CE2 X dl (uTop (X.S C0 CE1 CE2) i)) = (Nl C0 CE1 CE2 X dl x i).sup id := by sorry
