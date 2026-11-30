-- Prove2me | solution 1 for P2M_LateralTheory_E_LeafFiltPf_coe_zero__e77579ae10ae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:52:33.135654+00:00
-- url     : https://prove2.me/submissions/3a27f9de-83a7-4e0e-8713-575c08a14d17

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_2f.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_LeafFiltPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafFiltPf
variable {R : Type} [CommRing R] (K : Cx R) (F : Shv R) (n : ℤ)
namespace LateralTheory.E.LeafFiltPf
theorem _root_.solution {K L : Cx R} {m : ℤ} : ((0 : Cocycle K L m) : Cochain K L m) = 0 := rfl
end LateralTheory.E.LeafFiltPf
