-- Prove2me | solution 2 for CrystallineSemistableComparison.Pb.phiA_iter
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:32:12.479351+00:00
-- url     : https://prove2.me/submissions/1034b42a-bd78-4443-b1ab-806c618e39b5

import Mathlib
import Definitions.hex_b0.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_ExistsAlpha
import Definitions.hex_ac.hex_ce.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_NuPull
import Definitions.hex_c6.hex_6a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_BcTens
import Definitions.hex_05.hex_95.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_SmoothModelFiniteLengthLink
import Definitions.hex_c2.hex_b4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_LsSeqEq
import Definitions.hex_20.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthOfLseqFirstStatement
import Definitions.hex_e6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitDivisibleOfVanishingLevelStatement
import Definitions.hex_ae.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleFiniteLimitOfLseqStatement
import Definitions.hex_4a.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedCokernelLimitToLevelStatement
import Definitions.hex_f7.hex_c9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PhiAIter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : Res l K)
variable {N : ℕ} (hT : Mid.TeichmullerCongruence r N)
theorem solution (N : ℕ) (a : Acris l) : Mid.phiA l N a = (ACris.phi ℂ_[l] l)^[N] a := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
