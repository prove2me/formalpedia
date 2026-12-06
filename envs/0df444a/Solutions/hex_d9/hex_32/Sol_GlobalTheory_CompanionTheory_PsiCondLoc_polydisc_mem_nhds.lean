-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PsiCondLoc.polydisc_mem_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:26:51.843618+00:00
-- url     : https://prove2.me/submissions/e54ce748-2f30-469a-883c-6163588fec17

import Mathlib
import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_0e.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCovering_NCovAd
import Definitions.hex_09.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraMore
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PsiCondLoc
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain Filter Topology Metric
open Formalism.L2.SG.Pf.RescaleCore.NCov.AdCocptW
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.PsiCondLoc
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) : {x : Ainf F | ∀ w, ‖x w‖ < ε} ∈ 𝓝 (0 : Ainf F) := by
  have h : Metric.ball (0 : ∀ w : InfinitePlace F, w.Completion) ε ∈ 𝓝 (0 : ∀ w : InfinitePlace F, w.Completion) :=
    Metric.ball_mem_nhds _ hε
  refine Filter.mem_of_superset h fun x hx w => ?_
  have h1 := (dist_pi_lt_iff hε).1 (mem_ball.1 hx) w
  rwa [Pi.zero_apply, dist_zero_right] at h1
end GlobalTheory.CompanionTheory.PsiCondLoc
