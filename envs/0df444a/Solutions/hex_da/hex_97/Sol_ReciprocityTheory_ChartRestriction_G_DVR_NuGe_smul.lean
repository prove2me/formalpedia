-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.NuGe.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:08:35.198743+00:00
-- url     : https://prove2.me/submissions/34b9a37d-e4e2-434f-af2f-d4d3bd9725a6

import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_80.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ConstBFMul
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi IsLocalRing QForm
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
  {v : AddValuation F (WithTop ℚ)}
variable (Q : D.toPre.X → ℤ)
namespace ReciprocityTheory.ChartRestriction.G.DVR
namespace NuGe
theorem _root_.solution {k : ℕ} {s s' : Fam D.toPre F k} {r q : ℚ} {ζ : F}
    (hq : ((q : ℚ) : WithTop ℚ) ≤ v ζ) (hs : Fam.IsSmul D.toPre F ζ s s') (h : NuGe D Q F v k s r) :
    NuGe D Q F v k s' (r + q) := by
  intro χ
  have := (h χ).smul hq (hs χ)
  exact this.mono (by linarith)
end NuGe
end ReciprocityTheory.ChartRestriction.G.DVR
