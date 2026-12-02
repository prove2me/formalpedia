-- Prove2me | Theorems.hex_3f.hex_b5.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_E_D_cobd
-- name    : Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.E_D_cobd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:17:00.799195+00:00
-- url     : https://prove2.me/theorems/3fb5efcd-2efc-42af-a401-52ada46de1a1
-- title:
--   Zero Point Group Law: E D cobd
-- statement:
--   The Zero Point Group Law construction uses the E D cobd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L94-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L94-L123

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

theorem Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.E_D_cobd (G : FGLaw C dd) (A : PS C 1 dd) (j : Fin dd) :
    ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) (MvPowerSeries.pderiv C ((1 : Fin 2), j) (cobd G.F A)) =
      ∑ r, MvPowerSeries.pderiv C ((0 : Fin 1), r) A *
          ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) (MvPowerSeries.pderiv C ((1 : Fin 2), j) (G.F r)) -
        ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd)
          (ev (n := 2) ![pt C dd 1] (MvPowerSeries.pderiv C ((0 : Fin 1), j) A)) := by sorry
