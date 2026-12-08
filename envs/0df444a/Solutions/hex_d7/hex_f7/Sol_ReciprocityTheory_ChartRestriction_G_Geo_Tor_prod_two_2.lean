-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.prod_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:06:23.748025+00:00
-- url     : https://prove2.me/submissions/5a402017-d40d-4cd5-a1b4-9052935d2000

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
theorem solution {T T' : Over S} (ρ : T' ⟶ T) (a b : T ⟶ A) (m n : ℤ) {U : Type} [CommGroup U] (h : (T'.left ⟶ A.left) → U) :
    ∏ i, h (ρ.left ≫ (![a.left, b.left] : Fin 2 → _) i) ^ (![m, n] : Fin 2 → ℤ) i = h (ρ ≫ a).left ^ m * h (ρ ≫ b).left ^ n := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold left; first | rfl | omega | ring | norm_num | simp_all | grind)
