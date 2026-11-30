-- Prove2me | Theorems.hex_33.hex_5d.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_A1_cmpD_sum__04c91ad2e293
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_A1_cmpD_sum__04c91ad2e293
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:28:31.408121+00:00
-- url     : https://prove2.me/theorems/335d0b05-26a5-5b05-84bf-9019dd31a0d8
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series A1 cmp D sum  04c91ad2e293: P2 M Formalism Main Notions N Frobenius Power Series A1 cmp D sum  04c91ad2e293
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series A1 cmp D sum  04c91ad2e293 construction uses the P2 M Formalism Main Notions N Frobenius Power Series A1 cmp D sum  04c91ad2e293 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ArcSingleTypeBound.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ArcSingleTypeBound.lean#L34-L46

import Definitions.hex_59.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ImportsAlt
import Definitions.hex_fe.hex_e7.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcBasic
import Definitions.hex_5a.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LiftsAtThickLetterType
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_40.hex_7b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcSingleTypeBound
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
open Formalism.MainNotions.N.FrobeniusPowerSeries.A1
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_A1_cmpD_sum__04c91ad2e293 {ι : Type} (s : Finset ι) (y : ι → W.DD T) (hy : ∀ k ∈ s, y k ∈ W.N T) :
    cmpD W T (∑ k ∈ s, y k) = ∑ k ∈ s, cmpD W T (y k) := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«A1».«cmpD_sum'» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_A1_cmpD_sum__04c91ad2e293
