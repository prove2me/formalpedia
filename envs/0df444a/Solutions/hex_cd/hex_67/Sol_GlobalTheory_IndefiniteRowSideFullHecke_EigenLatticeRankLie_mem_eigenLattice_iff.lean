-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie.mem_eigenLattice_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:19:48.076694+00:00
-- url     : https://prove2.me/submissions/f90dd7bc-38ac-479c-bcc9-e4f400977fbb

import Mathlib
import Definitions.hex_be.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LieEig
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_b0.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EigenLatticeRankLie
import Theorems.hex_3c.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_tmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {n : ℕ}
  {x : ∀ m : ℕ, Chart.sp (R₀ := R) (Chart.JetR R (Fin n) m) ⟶ G}
namespace GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie
theorem _root_.solution (hx : Chart.IsUnivChart G n x) {O : Type} [CommRing O] (act : OAct O G) (τ : O →+* R)
    (c : Fin n → R) :
    c ∈ eigenLattice hx act τ ↔ ∀ a, Chart.tvec (x := x) c ≫ act.act a =
      Chart.spMap (Chart.scaleD (τ a)) ≫ Chart.tvec (x := x) c := by
  refine forall_congr' fun a => ?_
  have := act.hom a
  rw [← Chart.tvec_tmap hx, ← Chart.tvec_smul hx]
  constructor
  · intro h
    exact congrArg _ h
  · intro h
    exact (Chart.tcoord_tvec hx _).symm.trans
      ((Chart.tcoord_congr hx h _ (Chart.isTan_tvec hx _)).trans (Chart.tcoord_tvec hx _))
end GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie
