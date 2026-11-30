-- Prove2me | solution 1 for GlobalTheory.T.perfectoid_xi_nonZeroDivisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:09:11.742868+00:00
-- url     : https://prove2.me/submissions/d6cf49f0-04be-499e-b8d8-5cc35f19d2dc

import Mathlib
import Definitions.hex_ac.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisor
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_d1.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisorStatement
import Theorems.hex_31.hex_52.Thm_GlobalTheory_CompanionTheory_UntiltRegular_untilt_regular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l), (l : A.U) ∈ nonZeroDivisors A.U ∧ A.xi ∈ nonZeroDivisors A.W ∧ ∀ (n : ℕ) (x : A.W), A.xi * x ∈ Ideal.span {(l : A.W) ^ n} → x ∈ Ideal.span {(l : A.W) ^ n} := by
  first | exact @GlobalTheory.CompanionTheory.UntiltRegular.untilt_regular | exact GlobalTheory.CompanionTheory.UntiltRegular.untilt_regular | (intros; apply GlobalTheory.CompanionTheory.UntiltRegular.untilt_regular <;> assumption)
end _root_.GlobalTheory.T
