-- Prove2me | Theorems.hex_03.hex_67.Thm_WeilConjectures_TraceFormula_Finiteness_bijective_stalkMap_generic
-- name    : WeilConjectures.TraceFormula.Finiteness.bijective_stalkMap_generic
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:38:26.419149+00:00
-- url     : https://prove2.me/theorems/03678128-6c18-5580-b116-318b4fbf43f2
-- title:
--   Stalks of the pushforward from the generic point
-- statement:
--   For $X$ integral and smooth of relative dimension 1 over a field, a separably closed geometric point $\xi$ of $\operatorname{Spec}k(X)$ and a sheaf $H$ on $\operatorname{Spec}k(X)$, the stalk map from $(\eta_*H)$ at $\eta\circ\xi$ to $H_\xi$ is bijective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]
attribute [local instance] WeilConjectures.Curve.rightAlg WeilConjectures.Curve.genericField
set_option maxHeartbeats 1600000
include c

theorem WeilConjectures.TraceFormula.Finiteness.bijective_stalkMap_generic {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (CommRingCat.of Ω) ⟶ Spec X.functionField)
    (H : SmallEtaleAbelianSheaf (Spec X.functionField)) :
    Function.Bijective (stalkMap (genericMap X) (ξ ≫ genericMap X) H ⟨ξ, rfl⟩).hom := by sorry
