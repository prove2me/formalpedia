-- Prove2me | Theorems.hex_3c.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_cas_pair_lt
-- name    : ReciprocityTheory.ChartRestriction.DS.SmDerA.cas_pair_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:18:33.617104+00:00
-- url     : https://prove2.me/theorems/3cbb7511-1809-539a-9974-521ffaa3cd33
-- title:
--   Sm Der A: cas pair lt
-- statement:
--   The Sm Der A construction uses the cas pair lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothA.lean#L414-L434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothA.lean#L414-L434

import Definitions.hex_dd.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDS
import Definitions.hex_67.hex_2c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothBr
import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.SmDerA
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] (E : Fin n → Fin n → Module.End ℂ M)

theorem ReciprocityTheory.ChartRestriction.DS.SmDerA.cas_pair_lt (ε : Fin n → Bool) {a b : Fin n} (hab : a < b) :
    -((casWt (a, b) * casSg ε (a, b)) • (actM E (casGen ε (a, b)) * actM E (casGen ε (a, b)))) +
      -((casWt (b, a) * casSg ε (b, a)) • (actM E (casGen ε (b, a)) * actM E (casGen ε (b, a)))) =
      E a b * E b a + E b a * E a b := by sorry
