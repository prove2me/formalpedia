-- Prove2me | solution 1 for P2M_LateralTheory_E_FreeCoprodPf_isIso_free___7445e4f2adad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:44:22.28156+00:00
-- url     : https://prove2.me/submissions/40fa4fda-9386-4bcf-bb0d-26e97d2d2e6a

import Definitions.hex_c1.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_CoprodPf
import Definitions.hex_4e.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_FreeCoprodPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite
open LateralTheory LateralTheory.E LateralTheory.E.FreeCoprodPf
variable {ι : Type} (X : ι → Scheme.{0})
variable (R : Type) [CommRing R]
namespace LateralTheory.E.FreeCoprodPf
theorem _root_.solution : IsIso ((free R).map (φ X)) := by
  have h1 : Scheme.etaleTopology.W (ψ X) := GrothendieckTopology.W_of_isLocallyBijective _ _
  have h2 := Scheme.etaleTopology.W_of_preservesSheafification (ModuleCat.free (ULift.{1} R)) _ h1
  rw [GrothendieckTopology.W_iff] at h2
  exact h2
end LateralTheory.E.FreeCoprodPf
