-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.hmap_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:41:34.151592+00:00
-- url     : https://prove2.me/submissions/4be1ca1f-2542-4acf-bed3-2898929868c5

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_b4.hex_1b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRefinePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
variable {d : ℕ}
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (H : Hens) {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B} {φ ψ : A →+* B}
    (e : φ = ψ) (h : I ≤ J.comap φ) (h' : I ≤ J.comap ψ) : H.map φ h = H.map ψ h' := by subst e; rfl
end LateralTheory.CohomologicalPurity.TubeCut
