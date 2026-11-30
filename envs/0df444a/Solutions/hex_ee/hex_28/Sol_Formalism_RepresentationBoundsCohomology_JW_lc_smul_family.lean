-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JW.lc_smul_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:08:29.551826+00:00
-- url     : https://prove2.me/submissions/bdd5c450-d028-4c5e-8a05-b757ef0c5286

import Definitions.hex_8c.hex_0d.Def_Formalism_WachLatticeTwists_DenseTopActions_Statement
import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JW
open Matrix Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
variable {A : Type} [CommRing A] {ι : Type} {D : Type} [AddCommGroup D] [Module A D]
  {As : Type} [CommRing As]
namespace Formalism.RepresentationBoundsCohomology.JW
theorem _root_.solution (jS : As →+* (ι → A)) {r : ℕ} (b : Fin r → ι → D) (v : Fin r → As)
    (a : ι → A) : lc jS (fun l => a • b l) v = a • lc jS b v := by
  simp only [lc, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
end Formalism.RepresentationBoundsCohomology.JW
