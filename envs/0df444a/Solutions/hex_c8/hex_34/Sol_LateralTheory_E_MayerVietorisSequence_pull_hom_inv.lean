-- Prove2me | solution 1 for LateralTheory.E.MayerVietorisSequence.pull_hom_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:49:51.990232+00:00
-- url     : https://prove2.me/submissions/19506032-4538-4d9c-b3a2-72a7185f66e9

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_04.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.MayerVietorisSequence
variable (R : Type) [CommRing R]
namespace LateralTheory.E.MayerVietorisSequence
theorem _root_.solution {E E' : Spc} (e : E ⟶ E') [IsIso e] (F : Shv R) (n : ℤ) (x : H R E F n) :
    pull R e F n (pull R (inv e) F n x) = x := by
  rw [← pull_comp, IsIso.hom_inv_id, pull_id]
end LateralTheory.E.MayerVietorisSequence
