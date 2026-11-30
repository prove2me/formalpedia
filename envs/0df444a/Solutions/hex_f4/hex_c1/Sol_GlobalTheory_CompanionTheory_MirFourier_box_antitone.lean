-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirFourier.box_antitone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:35:19.095139+00:00
-- url     : https://prove2.me/submissions/00cdbd83-7dc1-4137-bb6f-11c4dc7e6615

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_b8.hex_82.Def_GroundTheory_LocalFields_LocalFourierChar
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Theorems.hex_f3.hex_df.Thm_GroundTheory_LocalField_valBall_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirFourier
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.MirFourier
theorem _root_.solution (n : ℕ) {M N : ℤ} (h : M ≤ N) : box k n N ≤ box k n M :=
  fun _ hx i => valBall_antitone h (hx i)
end GlobalTheory.CompanionTheory.MirFourier
