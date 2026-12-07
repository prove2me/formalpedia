-- Prove2me | solution 1 for CompanionTheory.WaveGrid.Tied.expBall_of_hyps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:12:42.0679+00:00
-- url     : https://prove2.me/submissions/4928cbf5-fc42-4dba-b838-eb29cc1d5dfe

import Definitions.hex_fa.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TBBTie
import Definitions.hex_65.hex_8a.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_GapSizes
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_77.hex_b2.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_KDecayOfGap
import Definitions.hex_4e.hex_db.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_FamilyThroughDiscreteSeries
import Definitions.hex_b0.hex_44.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_TypeHC
import Definitions.hex_d8.hex_5b.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NqOfLamData
import Definitions.hex_40.hex_d9.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_TiedNum
import Theorems.hex_42.hex_7c.Thm_CompanionTheory_WaveGrid_Ball_wave_ball_estimate_dual
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Tied
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.L2.SG.Pf.BesselExpansion Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Coef
namespace CompanionTheory.WaveGrid.Tied
theorem _root_.solution (H : BranchingSupport.Hyps) : ExpBall :=
  fun C hC P Wp Wq _ _ _ _ _ _ p lam b bv ga h q0 a₁ R0 f ν₀ =>
    Ball.wave_ball_estimate_dual H C hC P Wp Wq p lam b bv ga h q0 a₁ R0 f ν₀
end CompanionTheory.WaveGrid.Tied
