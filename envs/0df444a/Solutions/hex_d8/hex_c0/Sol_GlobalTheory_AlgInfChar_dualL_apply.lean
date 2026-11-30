-- Prove2me | solution 1 for GlobalTheory.AlgInfChar.dualL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:09:12.172031+00:00
-- url     : https://prove2.me/submissions/e5b0d3d7-f02b-4c48-a18d-4e6b96b74a2b

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Topology GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL
open GlobalTheory GlobalTheory.AlgInfChar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.AlgInfChar
theorem _root_.solution (Ξ : AlgRep E a) (i j : Fin a) (x : Cinf E) : dualL Ξ i j x = dualS Ξ i j x := rfl
end GlobalTheory.AlgInfChar
