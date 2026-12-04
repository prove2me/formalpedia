-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.Vn.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:42:53.33515+00:00
-- url     : https://prove2.me/submissions/4a03d3d5-3a85-4cf0-9ea8-fbb4156f61f7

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
theorem _root_.solution {t : ℕ} {x : ∀ p q, K.X p q} (h : Vn K t x) : Vn K (t + 1) x := fun p q hq => h p q (by omega)
end Vn
end GlobalTheory.CompanionTheory.OneSurjC
