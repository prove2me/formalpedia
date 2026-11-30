-- Prove2me | Theorems.hex_31.hex_d0.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DYB_InN_i___67df3bb28e32
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DYB_InN_i___67df3bb28e32
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:04:29.366813+00:00
-- url     : https://prove2.me/theorems/31d0ffd1-ed73-56bf-b621-e127c1e3f3ca
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series DYB In N i   67df3bb28e32: P2 M Formalism Main Notions N Frobenius Power Series DYB In N i   67df3bb28e32
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series DYB In N i   67df3bb28e32 construction uses the P2 M Formalism Main Notions N Frobenius Power Series DYB In N i   67df3bb28e32 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/PpLeHLD.lean#L98-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/PpLeHLD.lean#L98-L122

import Definitions.hex_43.hex_5a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCrystalline
import Definitions.hex_4e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_PpLeHLD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.DYB
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]
variable (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DYB_InN_i___67df3bb28e32 (T : LocLat G Qp LL O) (c : ZMod n) {x : W.DD T}
    (hx : Formalism.MainNotions.LiftingTheory.InNΔi W T c x) : Formalism.MainNotions.LiftingTheory.InNΔi W T c (W.γ T x) := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«DYB».«InNΔi_γ» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DYB_InN_i___67df3bb28e32
