-- Prove2me | Theorems.hex_08.hex_fa.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_eq_zero_of_ge_all
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePE0.eq_zero_of_ge_all
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:15:59.097434+00:00
-- url     : https://prove2.me/theorems/08fa61fc-ff11-5662-bb64-de5d6355dd42
-- title:
--   Row Tie PE0: eq zero of ge all
-- statement:
--   The Row Tie PE0 construction uses the eq zero of ge all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSubstEqSum.lean#L64-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSubstEqSum.lean#L64-L80

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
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
open Formalism.L2.FormalSeriesBounds.RowTiePE0
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.RowTiePE0.eq_zero_of_ge_all {x : C} (h : ∀ w : ℝ, V.Ge w x) : x = 0 := by sorry
