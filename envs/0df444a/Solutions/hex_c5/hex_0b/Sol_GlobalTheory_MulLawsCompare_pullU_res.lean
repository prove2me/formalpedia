-- Prove2me | solution 1 for GlobalTheory.MulLawsCompare.pullU_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:27:23.60199+00:00
-- url     : https://prove2.me/submissions/4b0abb41-cd69-4c32-88c3-0c8ba5cbf99f

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c4.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_MultiplicationEtaleTorsion
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_e7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NatCastNeZeroOfIsUnit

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MulLawsCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationEtaleTorsion
namespace GlobalTheory.MulLawsCompare
theorem _root_.solution {X Y : Scheme.{0}} (f : Y ⟶ X) {U V : X.Opens} (h : U ≤ V) (u : Γ(X, V)ˣ) :
    pullU f U (res h u) = res (fun _ hy => h hy : f ⁻¹ᵁ U ≤ f ⁻¹ᵁ V) (pullU f V u) := by
  ext
  simp only [res, pullU, Units.coe_map, MonoidHom.coe_coe]
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, f.naturality]
  rfl
end GlobalTheory.MulLawsCompare
