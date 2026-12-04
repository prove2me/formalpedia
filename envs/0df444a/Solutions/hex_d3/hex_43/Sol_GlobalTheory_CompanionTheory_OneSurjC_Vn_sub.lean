-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.Vn.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:51:09.461155+00:00
-- url     : https://prove2.me/submissions/89d5be11-ceee-4983-9704-8fca0c94789b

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
namespace Vn
theorem _root_.solution {t : ℕ} {x y : ∀ p q, K.X p q} (h : Vn K t x) (h' : Vn K t y) : Vn K t (x - y) := fun p q hq => by
  rw [Pi.sub_apply, Pi.sub_apply, h p q hq, h' p q hq, sub_zero]
end Vn
end GlobalTheory.CompanionTheory.OneSurjC
