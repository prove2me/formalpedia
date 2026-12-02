-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.LX.evalAt_comp_appLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T13:37:44.322154+00:00
-- url     : https://prove2.me/submissions/e1807c6d-3413-45f5-8cfd-85a79d2fd63f

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_00.hex_c7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocExactC
import Definitions.hex_09.hex_ee.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocExactB
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_ed.hex_69.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocExact
import Theorems.hex_5a.hex_f9.Thm_GlobalTheory_Retract_appLE_comp_appLE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ}
open CrystallineSemistableComparison.Pb.LX
namespace CrystallineSemistableComparison.Pb.LX
theorem _root_.solution {A : Type} [CommRing A] {Y Z : Scheme.{0}} (x : Spec (CommRingCat.of A) ⟶ Y) (f : Y ⟶ Z)
    (U : Z.Opens) (h : ⊤ ≤ x ⁻¹ᵁ (f ⁻¹ᵁ U)) (h' : ⊤ ≤ (x ≫ f) ⁻¹ᵁ U) (a : Γ(Z, U)) :
    GlobalTheory.Cris.evalAt (x ≫ f) U h' a = GlobalTheory.Cris.evalAt x (f ⁻¹ᵁ U) h (f.appLE U (f ⁻¹ᵁ U) le_rfl a) := by
  unfold GlobalTheory.Cris.evalAt
  rw [← Scheme.Hom.appLE_comp_appLE x f U (f ⁻¹ᵁ U) ⊤ le_rfl h]
  rfl
end CrystallineSemistableComparison.Pb.LX
