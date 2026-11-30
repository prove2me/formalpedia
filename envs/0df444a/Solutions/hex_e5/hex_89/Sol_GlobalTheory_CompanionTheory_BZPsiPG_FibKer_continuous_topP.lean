-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPsiPG.FibKer.continuous_topP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:56:56.928797+00:00
-- url     : https://prove2.me/submissions/0618079a-0cc8-49ab-a457-9e4ca8358eed

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_6c.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactCosetSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.FibKer
variable {k : Type}
namespace GlobalTheory.CompanionTheory.BZPsiPG.FibKer
theorem _root_.solution [TopologicalSpace k] (i t : ℕ) : Continuous (topP (k := k) i t) :=
  continuous_pi fun _ => continuous_apply _
end GlobalTheory.CompanionTheory.BZPsiPG.FibKer
