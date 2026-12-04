-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.fundamental_domain_discrete_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:47:34.536657+00:00
-- url     : https://prove2.me/submissions/95aa7f7b-9830-40d5-b0e4-d80f2fae2363

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_5d.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_DensRat
import Definitions.hex_c0.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_EmbeddingLinearIndependent
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_ea.hex_32.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LogNormEstimates
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_14.hex_5a.Thm_Formalism_L2_SG_Pf_finite_adeles_group_t2
import Theorems.hex_4e.hex_e9.Thm_Formalism_L2_SG_Pf_gf_discrete
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory NumberField Topology
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.L2.SG.Pf.Tau
variable (I : AutInst)
variable {I}
namespace CompanionTheory.D.gk.RF
theorem _root_.solution : GamSub → GFDisc := by
  intro _ I C hC
  have := Formalism.L2.SG.Pf.finite_adeles_group_t2 I
  have := Formalism.L2.SG.Pf.gf_discrete I
  have hcl : IsClosed ((rr_GF I : Subgroup I.GA) : Set I.GA) := Subgroup.isClosed_of_discrete
  exact (hC.inter_right hcl).finite
    (IsDiscrete.mono (isDiscrete_iff_discreteTopology.2 this) Set.inter_subset_right)
end CompanionTheory.D.gk.RF
