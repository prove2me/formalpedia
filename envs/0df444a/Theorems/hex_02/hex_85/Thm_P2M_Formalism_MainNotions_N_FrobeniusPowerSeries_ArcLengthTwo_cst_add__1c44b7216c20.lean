-- Prove2me | Theorems.hex_02.hex_85.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_cst_add__1c44b7216c20
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_cst_add__1c44b7216c20
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:04:23.968318+00:00
-- url     : https://prove2.me/theorems/0285cdc5-8f8c-5253-8248-7795c6f3c79c
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two cst add  1c44b7216c20: P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two cst add  1c44b7216c20
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two cst add  1c44b7216c20 construction uses the P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two cst add  1c44b7216c20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/CoeffXSubCPowSelf.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/CoeffXSubCPowSelf.lean#L31-L33

import Definitions.hex_4f.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RepVVSmulA
import Definitions.hex_97.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CoeffXSubCPowSelf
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
open PowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwo
variable {W : LocWach PD LL O v n} [IsDomain O] [IsDiscreteValuationRing O] (Br : PhiBridge W) (a : ZMod n)

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_cst_add__1c44b7216c20 (F G : PowerSeries O) : Br.cst (F + G) = Br.cst F + Br.cst G := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«ArcLengthTwo».«cst_add'» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_cst_add__1c44b7216c20
