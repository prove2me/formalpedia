-- Prove2me | solution 2 for GlobalTheory.T.norm_meanInf_posLog_le_definiteThetaPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:59:34.105166+00:00
-- url     : https://prove2.me/submissions/1c703475-e53a-418e-a137-60ad443c39df

import Mathlib
import Definitions.hex_14.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormMeanInfPosLogLeDefiniteThetaPair
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormMeanInfPosLogLeDefiniteThetaPairStatement
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_84.hex_51.Thm_GlobalTheory_ArchFree_norm_norm_meanInf_posLog_le
import Theorems.hex_25.hex_57.Thm_GlobalTheory_ArchNorm_norm_meanInf_posLog_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∃ C : ℝ, 0 < C ∧ ∀ (D : D7), ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (t0 : ℂ) (Q : ℕ), Crv D cc δ → GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0 → 0 < Q → ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (σ : K →+* ℂ) (N : ℕ) (B L : ℝ) (P : Pair D cc δ t0 Q) (x : K), 1 ≤ N → 1 ≤ B → 1 ≤ L → Real.log D.host.rdE ≤ L → |logDerivativeAtOne D| ≤ L → P.Small N B → σ x = (P.norm : ℂ) → Formalism.PairingDivisionLocalBalance.meanInf K (fun v => Real.posLog ‖v.embedding x‖) ≤ C * fF D * (2 * (N : ℝ)) * B * (L + Real.log (B * (2 * (N : ℝ)))) + C * fF D * (N : ℝ) ^ 2 * (L + Real.log ((fF D : ℝ) * (2 * (N : ℝ)) * B)) + C * (N : ℝ) ^ 2 * Real.log Q := by
  first | exact @GlobalTheory.ArchFree.norm.norm_meanInf_posLog_le | exact GlobalTheory.ArchFree.norm.norm_meanInf_posLog_le | (intros; apply GlobalTheory.ArchFree.norm.norm_meanInf_posLog_le <;> assumption)
end _root_.GlobalTheory.T
