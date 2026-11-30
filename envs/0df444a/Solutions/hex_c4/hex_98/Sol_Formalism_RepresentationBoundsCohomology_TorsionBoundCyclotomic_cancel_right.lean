-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.cancel_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:19:24.816081+00:00
-- url     : https://prove2.me/submissions/3e32b0c3-08ef-4dad-9fcd-f0538479b02e

import Definitions.hex_ae.hex_05.Def_Formalism_WachLatticeTwists_HodgeTateChains_ProductEqXiPowerSmulOne
import Definitions.hex_8d.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbationStatement
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution {WC : Type} [CommRing WC] {r : ℕ} {Xx Xi A B : Matrix (Fin r) (Fin r) WC}
    (h1 : Xx * Xi = 1) (h : A * Xx = B * Xx) : A = B := by
  calc A = A * (Xx * Xi) := by rw [h1, Matrix.mul_one]
    _ = B * (Xx * Xi) := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
    _ = B := by rw [h1, Matrix.mul_one]
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
