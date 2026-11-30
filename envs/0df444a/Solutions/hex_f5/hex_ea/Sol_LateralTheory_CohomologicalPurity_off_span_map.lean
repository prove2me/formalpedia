-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.off_span_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:45:17.220884+00:00
-- url     : https://prove2.me/submissions/9427cd07-f81f-4096-ab36-6ad543505962

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
import Theorems.hex_49.hex_65.Thm_LateralTheory_CohomologicalPurity_off_span_singleton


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
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution {R S : CommRingCat.{0}} (ψ : R ⟶ S) (f : R) :
    off S ((Ideal.span {f}).map ψ.hom) = PrimeSpectrum.basicOpen (ψ.hom f) := by
  rw [Ideal.map_span, Set.image_singleton]
  exact TopologicalSpace.Opens.ext (off_span_singleton S (ψ.hom f))
end LateralTheory.CohomologicalPurity
