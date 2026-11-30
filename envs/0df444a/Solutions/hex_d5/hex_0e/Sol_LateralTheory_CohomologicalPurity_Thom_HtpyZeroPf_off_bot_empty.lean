-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf.off_bot_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:42:03.567429+00:00
-- url     : https://prove2.me/submissions/00fb30d3-8a35-4a9f-af53-42ed047daf43

import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
import Definitions.hex_95.hex_80.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyZeroPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf
namespace LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf
theorem _root_.solution (B : Type) [CommRing B] (J : Ideal B) (hJ : J = ⊥) : IsEmpty (off B J) := by
  refine ⟨fun x => x.2 ?_⟩
  subst hJ
  change ((⊥ : Ideal B) : Set B) ⊆ ((x.1 : PrimeSpectrum B).asIdeal : Set B)
  intro a ha
  rw [SetLike.mem_coe, Ideal.mem_bot] at ha
  rw [SetLike.mem_coe, ha]
  exact Ideal.zero_mem _
end LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf
