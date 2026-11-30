-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.torusPins_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:52:15.132842+00:00
-- url     : https://prove2.me/submissions/fc657488-a0e1-445b-911d-b18fd6697a5b

import Definitions.hex_4c.hex_f9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_LatticeTraceImaginaryPart
import Definitions.hex_9f.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_Pin4
import Definitions.hex_0d.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_TorusLinv
import Definitions.hex_13.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_DifferentiableConjConj
import Theorems.hex_21.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Linv_Lmap
import Theorems.hex_b5.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_pin1
import Theorems.hex_0d.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_pin2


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
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex
  ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi MonObj
open scoped ComplexConjugate CategoryTheory.Obj
attribute [local instance] Classical.propDecidable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
  {U : Unf Xo c σ r} (hU : IsUnf U) (hσ : GoodEmb c σ) {k : U.Comp} {x : (U.X k).dom}
  (W : UnfAt U k x) (A : ReciprocityTheory.ChartRestriction.G.I2.TorusAt (U.X k) x.1)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hx : (U.X k).IsOrtho x.1) (Wu : UnitAt W) (hθ : Differentiable ℂ Wu.θ)
    (h4 : ∀ a, ((A.T.eps (A.φ ((W.φ k a : (U.X k).Λ) : Fin r → E)) : ℤ) : ℂ) = Wu.χl (W.Pm a)) :
    TorusPins W Wu (Aθ hU hσ W A hx Wu hθ h4) (Lmap hU hσ W A) := by
  refine ⟨fun a => pin1 hU hσ W A hx a, fun z z' => pin2 hU hσ W A hx Wu z z', fun z => ?_, h4⟩
  show star (Wu.θ (star (Linv hU hσ W A (Lmap hU hσ W A z)))) = _
  rw [Linv_Lmap hU hσ W A hx]
end ReciprocityTheory.ChartRestriction.G.PullbackSections
