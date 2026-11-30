-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Fa.E_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:57:32.55673+00:00
-- url     : https://prove2.me/submissions/e846cbc4-8cd8-405a-b1ab-51045c89a45d

import Mathlib
import Definitions.hex_14.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_TwistedRepresentations_Tens
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_bb.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeLimitSystemStatement
import Definitions.hex_b0.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_ExistsAlpha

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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Fa
variable {W A : Type} [CommRing W] [CommRing A] [Algebra W A]
variable {S S' : Sys.{1} W} {T T' H H' : Sys.{1} A}
namespace CrystallineSemistableComparison.Pb.Fa
theorem _root_.solution (g : Sys.Hom S T (algebraMap W A)) (n : ℕ) (a : A) (y : S.lim) : E g n (a ⊗ₜ y) = a • g.f n (y.1 n) := rfl
end CrystallineSemistableComparison.Pb.Fa
