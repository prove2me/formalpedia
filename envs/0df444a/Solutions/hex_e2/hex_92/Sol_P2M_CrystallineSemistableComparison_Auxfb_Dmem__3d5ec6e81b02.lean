-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_Auxfb_Dmem__3d5ec6e81b02
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:41:19.576522+00:00
-- url     : https://prove2.me/submissions/b94316e7-28ed-48f1-b0f4-7111db605bf3

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_77.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexFlipIsomorphismStatement
import Definitions.hex_81.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatTransUpToSqPullbackStatement
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfb
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.Auxfb
theorem _root_.solution (K : DCx.{w} R) (N : ℕ) (y : ∀ p q, K.X p q) (hy : ∀ p q, p + q + 1 ≠ N → y p q = 0) :
    K.D y ∈ K.T N := by
  intro p q h
  rcases p with _ | p <;> rcases q with _ | q
  · simp [DCx.D_apply, DCx.Dh, DCx.Dv]
  · simp [DCx.D_apply, DCx.Dh, DCx.Dv, hy 0 q (by omega)]
  · simp [DCx.D_apply, DCx.Dh, DCx.Dv, hy p 0 (by omega)]
  · simp [DCx.D_apply, DCx.Dh, DCx.Dv, hy p (q + 1) (by omega), hy (p + 1) q (by omega)]
end CrystallineSemistableComparison.Auxfb
