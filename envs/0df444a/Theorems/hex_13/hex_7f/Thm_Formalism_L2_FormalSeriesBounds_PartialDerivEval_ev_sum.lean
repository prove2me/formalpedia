-- Prove2me | Theorems.hex_13.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sum
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.ev_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:52:58.969115+00:00
-- url     : https://prove2.me/theorems/137f5685-304a-48a8-964d-a7fea6a9dcdd
-- title:
--   Partial Deriv Eval: ev sum
-- statement:
--   The Partial Deriv Eval construction uses the ev sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L43-L45

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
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
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {R : Type} [CommRing R] {d : ℕ}
variable {m n : ℕ} {a : Fin m → Pt R n d}

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.ev_sum (ha : Z0 a) {ι : Type} (s : Finset ι) (f : ι → PS R m d) :
    ev a (∑ i ∈ s, f i) = ∑ i ∈ s, ev a (f i) := by sorry
