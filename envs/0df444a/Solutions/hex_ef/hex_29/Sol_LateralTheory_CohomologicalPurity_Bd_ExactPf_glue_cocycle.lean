-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.ExactPf.glue_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:42:37.575177+00:00
-- url     : https://prove2.me/submissions/3fbbba79-5003-4a2a-9de0-3e7e9da5785f

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf
import Theorems.hex_d9.hex_8a.Thm_P2M_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb___2b67ff057045
import Theorems.hex_08.hex_5e.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb_zero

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd LateralTheory.CohomologicalPurity.Bd.ExactPf
variable {R : Type} [CommRing R] {A B D I : Cx R}
namespace LateralTheory.CohomologicalPurity.Bd.ExactPf
theorem _root_.solution {i : A ⟶ B} {l r : B ⟶ D} (h : Good i l r I) {k : ℤ} (c c' : Cochain B I k)
    (hc : δ k (k + 1) c = 0) (hc' : δ k (k + 1) c' = 0) (he : pb i c = pb i c') :
    ∃ b : Cocycle D I k, pb l b.1 = c ∧ pb r b.1 = c' := by
  obtain ⟨b, hl, hr⟩ := h.glue k c c' he
  refine ⟨Cocycle.mk b (k + 1) rfl (h.ext _ _ _ ?_ ?_), hl, hr⟩
  · rw [← pb_δ, hl, hc, pb_zero]
  · rw [← pb_δ, hr, hc', pb_zero]
end LateralTheory.CohomologicalPurity.Bd.ExactPf
