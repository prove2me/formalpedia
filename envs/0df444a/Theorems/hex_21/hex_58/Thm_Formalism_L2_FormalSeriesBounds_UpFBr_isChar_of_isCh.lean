-- Prove2me | Theorems.hex_21.hex_58.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_isChar_of_isCh
-- name    : Formalism.L2.FormalSeriesBounds.UpFBr.isChar_of_isCh
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:25:04.912444+00:00
-- url     : https://prove2.me/theorems/21583ee5-d9e0-4ccc-a32d-1a76a77a30b7
-- title:
--   Up FBr: is Char of is Ch
-- statement:
--   The Up FBr construction uses the is Char of is Ch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBr.lean#L33-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBr.lean#L33-L55

import Definitions.hex_77.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpF
import Definitions.hex_a7.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePFBMapSt
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_dc.hex_18.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBr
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
open Formalism.L2.FormalSeriesBounds.UpFBr
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ CharacteristicFromRanks ValuationFitting
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (IsCh dl res HasAF)
variable {C : Type} [Field C] [CharZero C] {V : VF C} {OE : Type} [CommRing OE] [StarRing OE] {dd : ℕ}
variable {R : Type} [CommRing R] [Algebra R C]

theorem Formalism.L2.FormalSeriesBounds.UpFBr.isChar_of_isCh (Y : FBChart C V OE dd) (hR : ∀ x : R, V.Ge 0 (algebraMap R C x))
    (FR : Fin dd → PS R 2 dd) (hF : ∀ i, Y.B.G.F i = toC (FR i))
    (hF0 : ∀ i, MvPowerSeries.constantCoeff (FR i) = 0) {u : PS R 1 dd} (hu : IsCh FR u) :
    Y.IsChar (toC u) := by sorry
