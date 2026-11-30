-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreFlat_segreIncl_89f60a812371
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:48:36.090452+00:00
-- url     : https://prove2.me/submissions/2f0c2d1a-078e-4c56-be88-262ae11df97f

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight gradedPiece hilbFn)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] (ι : K → Type)
variable (R : Type*) [CommRing R]
variable {ι R}
omit [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (p : MRing ι R) : segreFlat ι R (segreIncl ι R p) = p := by
  have : (segreFlatVal ι R ∘ fun v : Σ k, ι k => (⟨Sum.inr v.1, v.2⟩ : Σ k, segreIdx ι k)) = X := by
    funext v; rfl
  rw [segreFlat, segreIncl, aeval_rename, this, aeval_X_left_apply]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
