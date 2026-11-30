-- Prove2me | solution 1 for LateralTheory.E.LeafClosedImmSpreadPf.incl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:13:15.809654+00:00
-- url     : https://prove2.me/submissions/473e8c46-0b0d-495b-94b8-2c0f706d692f

import Definitions.hex_3c.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSeparatedPf
import Definitions.hex_a2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsClosedImmersionDescendsToSubring
import Definitions.hex_45.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LeafClosedImmSpreadPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafSpreadSeparatedPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafClosedImmSpreadPf
namespace LateralTheory.E.LeafClosedImmSpreadPf
theorem _root_.solution {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R S : Subalgebra k Ω} (h : R ≤ S)
    (h' : R.toSubring ≤ S.toSubring) :
    (ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap (Subring.inclusion h') : Sp S ⟶ Sp R) = incl h := rfl
end LateralTheory.E.LeafClosedImmSpreadPf
