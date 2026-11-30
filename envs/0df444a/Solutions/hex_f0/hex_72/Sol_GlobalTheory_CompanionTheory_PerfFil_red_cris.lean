-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfFil.red_cris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:39:56.758206+00:00
-- url     : https://prove2.me/submissions/dd6e02bc-e7b7-4d5a-b558-2057d4247ee1

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_0b.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationSpanDividedPowers
import Definitions.hex_de.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimePowAnnihilatorReductionStatement
import Definitions.hex_34.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorLiftKernelModPrimeStatement
import Definitions.hex_f4.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorLiftSurjectiveKernelLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfFil
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
namespace GlobalTheory.CompanionTheory.PerfFil
theorem _root_.solution {m n : ℕ} (h : n ≤ m) (a : Acris l) : A.red h (A.cris m a) = A.cris n a :=
  RingHom.congr_fun (ACris.ringHom_ext (F := (A.red h).comp (A.cris m)) (G := A.cris n) fun y => by
    rw [RingHom.comp_apply, cris_of, cris_of, red_mk]) a
end GlobalTheory.CompanionTheory.PerfFil
