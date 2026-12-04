-- Prove2me | solution 1 for Formalism.L2.SG.Closed.DiaFree_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:12:39.531158+00:00
-- url     : https://prove2.me/submissions/d6995c56-5bd6-4cc5-8eae-59831145d8dc

import Definitions.hex_55.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_ColsDim
import Definitions.hex_c8.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DensExact
import Definitions.hex_e2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_LemmaN
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_b4.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_ClassAct
import Definitions.hex_c0.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DiamondFree
import Definitions.hex_a4.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_MassRatio
import Definitions.hex_a2.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CMDegEq
import Definitions.hex_d9.hex_cb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CMDiscSq
import Definitions.hex_03.hex_f7.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CMEulerEq
import Definitions.hex_3f.hex_a5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FinOrdRedOne
import Definitions.hex_09.hex_64.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FlagRelevScalar
import Definitions.hex_20.hex_4a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_RootUnitModP
import Definitions.hex_ae.hex_4f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitNormRoot
import Definitions.hex_37.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensInert
import Definitions.hex_86.hex_38.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensSplit
import Definitions.hex_bc.hex_91.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FlagGramNonneg
import Definitions.hex_7e.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiaFixDim
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_25.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_DensInertDisplayHolds
import Theorems.hex_cc.hex_7b.Thm_Formalism_L2_SG_ClassAct_diaFree_of_isNeat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed
namespace Formalism.L2.SG.Closed
theorem _root_.solution {G : Type} [Group G] {Γ K K₀ D : Subgroup G} (hK : K ≤ K₀) (hD : D ≤ K₀)
    (hn : Formalism.UG.IsNeat Γ K₀) : Formalism.L2.SG.ClassAct.DiaFree Γ K D :=
  Formalism.L2.SG.ClassAct.diaFree_of_isNeat hK hD hn
end Formalism.L2.SG.Closed
