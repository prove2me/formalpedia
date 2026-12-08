-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.Thom.ActPf.actSp_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:12:53.300954+00:00
-- url     : https://prove2.me/submissions/be423da9-31f3-45d9-bd0d-710b2b165dec

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_a5.hex_6a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafActPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.ActPf
variable {d : ℕ} {A : Type} [CommRing A]
theorem solution (M : Matrix (Fin d) (Fin d) A) (hM : IsUnit M.det) {k : ℕ} (hk : k ≤ 1) {E' E : Spc}
    (g : E' ⟶ E) (a : E ⟶ Pj (d + 1) k) (b : E ⟶ sp A) :
    g ≫ actSp M hM hk a b = actSp M hM hk (g ≫ a) (g ≫ b) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
