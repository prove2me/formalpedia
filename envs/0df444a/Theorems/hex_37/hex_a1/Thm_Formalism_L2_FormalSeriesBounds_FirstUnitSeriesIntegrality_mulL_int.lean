-- Prove2me | Theorems.hex_37.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_mulL_int
-- name    : Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.mulL_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:31:53.142117+00:00
-- url     : https://prove2.me/theorems/37a1a732-ddd0-4d3e-84ab-cecd9a52c9bf
-- title:
--   First Unit Series Integrality: mul L int
-- statement:
--   The First Unit Series Integrality construction uses the mul L int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L121-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L121-L133

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
variable {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.mulL_int {V : VF C} (G : FGLaw C dd) (hF : ∀ i, IntS V (G.F i)) (n : ℕ) (i : Fin dd) :
    IntS V (mulL G.F n i) := by sorry
