-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeIndex.stabHat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:48:11.307139+00:00
-- url     : https://prove2.me/submissions/5b78d497-d0c0-4762-8688-8b3b042afc07

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeIndex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeIndex
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeIndex
theorem _root_.solution (D : D7) (N : Submodule (𝓞 D.host.E) (Fin D.R.k → D.host.E)) :
    letI := D.host.cmStar
    stabHat D N ≤ UPts D.sp.cm.sig D.sp.gram0 (FiniteAdeleRing (𝓞 D.host.F) D.host.F) := by
  intro g hg
  unfold stabHat levelAfL level at hg
  exact (Subgroup.mem_inf.mp hg).1
end GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeIndex
