-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.tanAdd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:50:16.486246+00:00
-- url     : https://prove2.me/submissions/ed77e548-613d-4e7d-b9da-8f21e30e99b8

import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Definitions.hex_5f.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeA
import Definitions.hex_ba.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TanAddPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (Xo : Moduli Dw l) : TanAddSt Xo := by
  intro S _ x w hw a b u₁ u₂ h₁ h₂
  have e₁ : u₁ = smT x a (ovT (t := Xo.univ.t) hw) := Over.OverMorphism.ext h₁
  have e₂ : u₂ = smT x b (ovT (t := Xo.univ.t) hw) := Over.OverMorphism.ext h₂
  rw [e₁, e₂, ← smT_add x _ (smT_zero_ovT hw)]
  rfl
end ReciprocityTheory.ChartRestriction.G.PullbackSections
