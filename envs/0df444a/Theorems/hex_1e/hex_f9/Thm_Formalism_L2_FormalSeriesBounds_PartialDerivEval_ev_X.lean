-- Prove2me | Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.ev_X
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:52:40.882927+00:00
-- url     : https://prove2.me/theorems/1ef94c01-e3b1-5c84-8b68-c69e6c46aae3
-- title:
--   Partial Deriv Eval: ev X
-- statement:
--   The Partial Deriv Eval construction uses the ev X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L50-L51

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.ev_X (ha : Z0 a) (k : Fin m) (i : Fin d) : ev a (X (k, i) : PS R m d) = a k i := by sorry
