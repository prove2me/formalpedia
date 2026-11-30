-- Prove2me | Theorems.hex_3a.hex_d3.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_filS___inv_ae6b1fb57117
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_filS___inv_ae6b1fb57117
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:20:05.795245+00:00
-- url     : https://prove2.me/theorems/3ad3e526-8c8d-5ef3-afdc-80111ef7e52d
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two fil S   inv ae6b1fb57117: P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two fil S   inv ae6b1fb57117
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two fil S   inv ae6b1fb57117 construction uses the P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two fil S   inv ae6b1fb57117 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/RepVVSmulA.lean#L93-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/RepVVSmulA.lean#L93-L100

import Definitions.hex_66.hex_9f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LiftsAtThinLetterType
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FilVSep
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Definitions.hex_e5.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AcoordSumVecMul
import Definitions.hex_2e.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LemGBInImgIff
import Definitions.hex_4f.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RepVVSmulA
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
open Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwo
variable (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_filS___inv_ae6b1fb57117 (T : LocLat G Qp LL O) {a c : ZMod n} (hac : c - ((1 : ℕ) : ZMod n) = a) {u : ℤ}
    {x : T.V ⊗[Qp] B} (hx : φVB PD (LL := LL) (V := T.V) x ∈ FilS W T c 1 u) : x ∈ FilS W T a 0 u := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«ArcLengthTwo».«filS_φ_inv» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_filS___inv_ae6b1fb57117
