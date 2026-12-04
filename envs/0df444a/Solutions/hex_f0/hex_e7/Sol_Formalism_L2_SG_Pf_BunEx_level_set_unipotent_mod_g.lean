-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BunEx.level_set_unipotent_mod_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:36:47.595152+00:00
-- url     : https://prove2.me/submissions/21525336-9d7d-4203-882e-2216939239ce

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Theorems.hex_42.hex_90.Thm_Formalism_L2_SG_Pf_BunEx_unipotence_mod_g
import Theorems.hex_07.hex_75.Thm_Formalism_L2_SG_Pf_BunEx_gD_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open scoped InnerProductSpace Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BunEx
variable {D : D7}
namespace Formalism.L2.SG.Pf.BunEx
theorem _root_.solution (A : UnitaryGroupInstance D) {L : UnitaryLatticeData D} (Rf : ReferenceFrame A L) (x : A.I.Gf)
    (hx : x ∈ K2set A.I (gD D) Rf.e0 Rf.z0 Rf.bw) : A.I.UnipMod (D.host.g 0) x := by
  have hn : 2 * D.R.rS + D.R.k + 1 ≤ A.I.n := by rw [A.n_eq, Formalism.MainNotions.S.dimS_eq]
  exact unipotence_mod_g A.I (gD D) (D.host.g 0) Rf.e0 Rf.f0 Rf.z0 Rf.bw Rf.bwd Rf.ew
    (Nat.pos_of_ne_zero (gD_ne D)) (Dvd.intro _ rfl) hn Rf.vectorsInLattice Rf.gramIntegral Rf.formsAtZero Rf.weightVectorsIntegral Rf.ew_idem
    Rf.ew_orth Rf.ew_int Rf.bw_w Rf.bwd_w Rf.bw_dual Rf.latticeSpan x hx
end Formalism.L2.SG.Pf.BunEx
