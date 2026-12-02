-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.subsingleton_H_twistingSheaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:40:50.637064+00:00
-- url     : https://prove2.me/submissions/6f3fd257-d635-4125-b028-c3f9cf0ed583

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_64.hex_9e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_f8.hex_5f.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Ordered
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Theorems.hex_57.hex_ef.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_nonempty_HTop_equiv
import Theorems.hex_85.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_subsingleton_H


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution {k : ℤ} (hk : 0 ≤ k) {p : ℕ} (hp : 0 < p) :
    Subsingleton (Sheaf.H.{w'} (modulesAb (twistingSheaf (grading A n) k)) p) := by
  rcases eq_or_ne p n with rfl | hpn
  · obtain ⟨e⟩ := nonempty_HTop_equiv.{w'} (A := A) k hp
    have : IsEmpty (NegMon p k) := ⟨fun m => by
      have hlt : ∑ j, m.1 j < 0 :=
        Finset.sum_neg (fun j _ => m.2.1 j) Finset.univ_nonempty
      rw [m.2.2] at hlt
      omega⟩
    exact e.toEquiv.subsingleton
  · exact subsingleton_H.{w'} k hp hpn
end GroundTheory.Arith.SchemeCoh.ProjSpace
