-- Prove2me | Theorems.hex_15.hex_17.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_sq_cong
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePProj.sq_cong
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:45:20.660885+00:00
-- url     : https://prove2.me/theorems/15171740-fe69-50ee-acc2-69e146843b38
-- title:
--   Row Tie PProj: sq cong
-- statement:
--   The Row Tie PProj construction uses the sq cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePProjFB.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePProjFB.lean#L50-L54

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
variable {O : Type} [CommRing O]

theorem Formalism.L2.FormalSeriesBounds.RowTiePProj.sq_cong {l : ℕ} {ε : O} (hε : ∃ y, ε * ε - ε = (l : O) * y) (n : ℕ) :
    ((l : O) ^ (n + 1)) ∣ ε ^ l ^ n * ε ^ l ^ n - ε ^ l ^ n := by sorry
