-- Prove2me | solution 1 for GlobalTheory.LieAway.tan_away_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:19:07.777043+00:00
-- url     : https://prove2.me/submissions/61a612d2-dc9e-448c-b591-b0c350094c66

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_7f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTangentIffTanS
import Theorems.hex_36.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_cover
import Theorems.hex_62.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_extend


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieAway
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [∀ s : R, Smooth (Chart.Gs G s).hom]
namespace GlobalTheory.LieAway
theorem _root_.solution (r : R) (hr : Nonempty (Chart.Chart (Chart.Gs G r)))
    {y : Chart.sp (R₀ := R) (DualNumber (Localization.Away r)) ⟶ G} (hy : Chart.TanS y) :
    ∃ N : ℕ, ∃ w : Chart.sp (R₀ := R) (DualNumber R) ⟶ G, Chart.TanS w ∧
      Chart.spMap (Chart.dualMapS (Algebra.ofId R (Localization.Away r))) ≫ w =
        Chart.spMap (Chart.scaleS (S := R) (algebraMap R (Localization.Away r) r ^ N)) ≫ y := by
  obtain ⟨n, s, hs, hC⟩ := Chart.exists_cover G
  let s' : Fin (n + 1) → R := Fin.cons r s
  have hs' : Ideal.span (Set.range s') = ⊤ := by
    rw [eq_top_iff, ← hs]
    apply Ideal.span_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨k.succ, Fin.cons_succ _ _ _⟩
  have C : ∀ k, Chart.Chart (Chart.Gs G (s' k)) := Fin.cases hr.some (fun k => (hC k).some)
  exact Chart.tan_extend s' hs' C 0 hy
end GlobalTheory.LieAway
