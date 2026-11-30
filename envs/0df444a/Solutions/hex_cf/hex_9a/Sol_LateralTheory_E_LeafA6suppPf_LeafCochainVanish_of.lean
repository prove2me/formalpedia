-- Prove2me | solution 1 for LateralTheory.E.LeafA6suppPf.LeafCochainVanish_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:07:48.322156+00:00
-- url     : https://prove2.me/submissions/fd401b33-baa2-4798-8ab4-0aa2f4d712ca

import Definitions.hex_88.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_LeafSupport
import Definitions.hex_7e.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_FirstChernNaturality
import Definitions.hex_9f.hex_b9.Def_Development_EtaleCohomology_EtaleSheaves_LeafCochainVanishPf
import Theorems.hex_ab.hex_f4.Thm_LateralTheory_E_LeafCochainVanishPf_cochain_zero_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.E.LeafA6suppPf
theorem _root_.solution : LateralTheory.E.LeafA6suppPf.LeafCochainVanish := by
  intro R _ U V E f g hc K k γ hU hV
  exact LateralTheory.E.LeafCochainVanishPf.cochain_zero_of E f g hc K k γ hU hV
end LateralTheory.E.LeafA6suppPf
