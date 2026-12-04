-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisRk1Theta.continuous_theta2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:57:59.558482+00:00
-- url     : https://prove2.me/submissions/ba821ac9-b18d-46f5-b977-34d30f026d96

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_83.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatUniformSummableMajorantStatement
import Definitions.hex_fe.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSetIntegralOfContinuousUncurry
import Theorems.hex_e3.hex_48.Thm_GlobalTheory_T_schwartz_bruhat_uniform_summable_majorant
import Theorems.hex_81.hex_2e.Thm_GroundTheory_Automorphic_Adele2_continuous_of_mem_schwartzBruhat2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.EisRk1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2 GroundTheory.Automorphic.GodementSection IdeleGroup
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1Theta
variable {K : Type*} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.EisRk1Theta
theorem _root_.solution {F : (Fin 2 → 𝔸[K]) → ℂ} (hF : F ∈ schwartzBruhat2 K) :
    Continuous (theta2 F) := by
  refine continuous_iff_continuousAt.2 fun h₀ ↦ ?_
  obtain ⟨C, hC, hh₀⟩ := exists_compact_mem_nhds h₀
  obtain ⟨u, hu, hFu⟩ := GlobalTheory.T.schwartz_bruhat_uniform_summable_majorant hF hC
  have hcont : ContinuousOn (theta2 F) C := by
    refine continuousOn_tsum (fun ξ ↦ Continuous.continuousOn ?_) hu fun ξ h hh ↦ hFu h hh ξ
    refine (continuous_of_mem_schwartzBruhat2 hF).comp ?_
    exact continuous_const.matrix_vecMul Units.continuous_val
  exact hcont.continuousAt hh₀
end GlobalTheory.CompanionTheory.EisRk1Theta
