-- Prove2me | Theorems.hex_43.hex_1b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthFourSecond_filS_shift
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthFourSecond.filS_shift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:38:12.658221+00:00
-- url     : https://prove2.me/theorems/431bac77-b585-53be-aabf-61104170fed9
-- title:
--   Arc Length Four Second: fil S shift
-- statement:
--   The Arc Length Four Second construction uses the fil S shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsHorizontalLiftOfLenThreeOfUp.lean#L94-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsHorizontalLiftOfLenThreeOfUp.lean#L94-L100

import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Definitions.hex_e5.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AcoordSumVecMul
import Definitions.hex_2e.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LemGBInImgIff
import Definitions.hex_6b.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCaseAOfP9
import Definitions.hex_52.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCore
import Definitions.hex_ba.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthFourCostBound
import Definitions.hex_5b.hex_1d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsHorizontalLiftOfLenThreeOfUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]
open scoped TensorProduct
open Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthFourSecond
variable (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthFourSecond.filS_shift (T : LocLat G Qp LL O) {a c : ZMod n} (s : ℕ) (h : a = c - (s : ZMod n)) {u : ℤ}
    {x : T.V ⊗[Qp] B} (hx : x ∈ FilS W T a 0 u) : ((φVB PD (LL := LL) (V := T.V)) ^ s) x ∈ FilS W T c s u := by sorry
