-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CommAlg.PairCocycleClosed.pairCocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T03:56:21.479735+00:00
-- url     : https://prove2.me/submissions/2c8de5cc-8ee6-409f-a35a-47f9b85d02a9

import Mathlib
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_be.hex_be.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_VerticalDivisorsCommuteStatement
import Definitions.hex_70.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagIndependenceStatement
import Definitions.hex_df.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PairCocycle
import Theorems.hex_38.hex_35.Thm_GlobalTheory_T_flag_independence
import Theorems.hex_9d.hex_1b.Thm_GlobalTheory_T_vertical_divisors_commute
import Theorems.hex_6a.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAddFirst_full_7b3fe873157e
import Theorems.hex_7f.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairCocycle_proof_17efe15c2763


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CommAlg GlobalTheory.CompanionTheory.CommAlg.PairCocycleClosed
open GroundTheory.Heights₂.Heights.NumbersDVR
namespace GlobalTheory.CompanionTheory.CommAlg.PairCocycleClosed
theorem _root_.solution : PairCocycle.Statement :=
  PairCocycle.proof GlobalTheory.T.flag_independence GlobalTheory.T.vertical_divisors_commute IntNumAddFirst.full
end GlobalTheory.CompanionTheory.CommAlg.PairCocycleClosed
