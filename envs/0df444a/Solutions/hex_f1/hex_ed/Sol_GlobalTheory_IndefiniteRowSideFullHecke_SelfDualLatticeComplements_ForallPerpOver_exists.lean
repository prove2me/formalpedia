-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeComplements.ForallPerpOver.exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:53:20.036383+00:00
-- url     : https://prove2.me/submissions/1cdf2336-2335-4069-bec3-53ec8e44919e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_10.hex_ee.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeComplements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeComplements
open NumberField Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeComplements
namespace ForallPerpOver
theorem _root_.solution (h : ForallPerpOver E) : ExistsPerpOver E := by
  intro W M P Q hW hM β P' Q' hs
  obtain ⟨⟨x, hx⟩, hall⟩ := h W M P Q hW hM β P' Q' hs
  exact ⟨x, hx, hall x hx⟩
end ForallPerpOver
end GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeComplements
