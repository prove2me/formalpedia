-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PolarLatticePairs.levelJ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:45:50.681498+00:00
-- url     : https://prove2.me/submissions/64d76328-e23c-4b91-abae-b8c422f95c05

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_f6.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_PolarLatticePairs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PolarLatticePairs
open NumberField IsDedekindDomain Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped Pointwise
namespace GlobalTheory.IndefiniteRowSideFullHecke.PolarLatticePairs
theorem _root_.solution (D : D7) {N : ℕ} (𝔮 : Ideal (𝓞 D.host.E)) (I : Finset (Fin N)) :
    levelJ D 𝔮 I ≤ intPts D N := fun _ h => h.1
end GlobalTheory.IndefiniteRowSideFullHecke.PolarLatticePairs
