-- Prove2me | Theorems.hex_09.hex_5f.Thm_Formalism_MainNotions_BridgeLemma_cfg_lam
-- name    : Formalism.MainNotions.BridgeLemma.cfg_lam
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:25:46.015185+00:00
-- url     : https://prove2.me/theorems/095f99ef-4064-49e8-b534-2f77d1eaa542
-- title:
--   Bridge Lemma: cfg lam
-- statement:
--   The Bridge Lemma construction uses the cfg lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CfgTopFalseIff.lean#L160-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CfgTopFalseIff.lean#L160-L178

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset

theorem Formalism.MainNotions.BridgeLemma.cfg_lam (D : D7) (τ : D.what₂.Tau) (a : Fin D.R.r) :
    (cfgOf D τ).lam (a.1 + 1) = lamS D.R (D.hc τ) a := by sorry
