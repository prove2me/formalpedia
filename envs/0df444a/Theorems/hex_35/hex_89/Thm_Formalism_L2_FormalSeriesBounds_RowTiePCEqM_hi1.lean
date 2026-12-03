-- Prove2me | Theorems.hex_35.hex_89.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqM_hi1
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePCEqM.hi1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T03:48:22.523875+00:00
-- url     : https://prove2.me/theorems/35892547-4b1e-5d1b-b0ed-07fbcea87bdf
-- title:
--   Row Tie PCEq M: hi1
-- statement:
--   The Row Tie PCEq M construction uses the hi1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqM2.lean#L110-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqM2.lean#L110-L179

import Definitions.hex_6f.hex_30.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqDer
import Definitions.hex_41.hex_c0.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqM2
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
open PartialDerivEval
open Formalism.L2.FormalSeriesBounds.RowTiePCEqM
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.RowTiePCEqM.hi1 (Y : FBChart C V O dd) (i : Fin dd) :
    ev (n := 2) (![pt C dd 0, 0, pt C dd 1] : Fin 3 → Pt C 2 dd) (pderiv C ((1 : Fin 3), i) Y.B.ph1) =
      ev (n := 2) (![0, pt C dd 1] : Fin 2 → Pt C 2 dd) (pderiv C ((0 : Fin 2), i) Y.h) -
        ∑ j, pderiv C ((0 : Fin 2), j) Y.h * ev (n := 2) ![pt C dd 0, 0] (pderiv C ((1 : Fin 2), i) (Y.B.G.F j)) := by sorry
