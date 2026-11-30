-- Prove2me | Theorems.hex_00.hex_62.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_projFB_of
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePProj.projFB_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:14:34.593617+00:00
-- url     : https://prove2.me/theorems/00623dde-023d-5dd3-a16e-8e38231bd9c5
-- title:
--   Row Tie PProj: proj FB of
-- statement:
--   The Row Tie PProj construction uses the proj FB of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePProjFB.lean#L268-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePProjFB.lean#L268-L327

import Definitions.hex_b8.hex_2e.Def_Formalism_LocalToGlobal_CharacterGerms_EndomorphismLimitIntegral
import Definitions.hex_11.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePProj
open PartialDerivEval RowTiePE0
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.RowTiePProj.projFB_of (hL : LSmallSt) (hLie : ProjLieSt) : ProjFBSt := by sorry
