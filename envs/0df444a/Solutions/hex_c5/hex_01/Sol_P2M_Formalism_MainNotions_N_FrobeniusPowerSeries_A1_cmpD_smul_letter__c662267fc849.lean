-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_A1_cmpD_smul_letter__c662267fc849
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:38:03.8385+00:00
-- url     : https://prove2.me/submissions/0c4a6720-94f5-42a5-ba47-21c6341c37a2

import Definitions.hex_59.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ImportsAlt
import Definitions.hex_fe.hex_e7.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcBasic
import Definitions.hex_5a.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LiftsAtThickLetterType
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_40.hex_7b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcSingleTypeBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_37.hex_69.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmpD_of_mem
import Theorems.hex_bf.hex_1e.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmp_smul_letter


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
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.A1
theorem _root_.solution (i : ZMod n) (a : LetA O n) {w : W.DD T} (hw : w ∈ W.N T)
    (hwi : (letE i : LetA O n) • w = w) :
    cmpD W T (a • w) = algebraMap O LL (PowerSeries.constantCoeff (a i)) • cmpD W T w := by
  rw [Formalism.MainNotions.UnusedSlot80.ArcF.cmpD_of_mem W T hw, Formalism.MainNotions.UnusedSlot80.ArcF.cmpD_of_mem W T ((W.N T).smul_mem a hw)]
  exact Formalism.MainNotions.UnusedSlot80.ArcF.cmp_smul_letter W T i a w hw hwi
end Formalism.MainNotions.N.FrobeniusPowerSeries.A1
