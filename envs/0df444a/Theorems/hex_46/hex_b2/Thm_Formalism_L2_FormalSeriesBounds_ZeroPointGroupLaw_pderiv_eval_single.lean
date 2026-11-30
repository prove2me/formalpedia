-- Prove2me | Theorems.hex_46.hex_b2.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_pderiv_eval_single
-- name    : Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.pderiv_eval_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:46:08.06181+00:00
-- url     : https://prove2.me/theorems/46b2b05c-af66-580b-a9ad-b42bcce07f87
-- title:
--   Zero Point Group Law: pderiv eval single
-- statement:
--   The Zero Point Group Law construction uses the pderiv eval single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L81-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L81-L88

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv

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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.pderiv_eval_single {n : ℕ} (a : Pt C n dd) (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) (f : PS C 1 dd)
    (q : Fin n × Fin dd) :
    MvPowerSeries.pderiv C q (ev (n := n) ![a] f) =
      ∑ r, ev (n := n) ![a] (MvPowerSeries.pderiv C ((0 : Fin 1), r) f) * MvPowerSeries.pderiv C q (a r) := by sorry
