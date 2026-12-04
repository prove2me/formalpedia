-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.Pv.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:40:17.991402+00:00
-- url     : https://prove2.me/submissions/64f4c6dd-7482-4f73-873e-1f8e1dc93127

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem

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
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R}
namespace GlobalTheory.CompanionTheory.OneSurjC
namespace Pv
theorem _root_.solution {n : ℕ} {x y : ∀ p q, K.X p q} (h : Pv K n x) (h' : Pv K n y) : Pv K n (x + y) := fun p q hq => by
  rw [Pi.add_apply, Pi.add_apply, h p q hq, h' p q hq, add_zero]
end Pv
end GlobalTheory.CompanionTheory.OneSurjC
