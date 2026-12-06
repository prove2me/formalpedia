-- Prove2me | solution 2 for GlobalTheory.T.intersection_number_finite_pushforward
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:31:56.194028+00:00
-- url     : https://prove2.me/submissions/7ec4b33c-79a5-4116-9b1f-8a441ad3403c

import Mathlib
import Definitions.hex_54.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberFinitePushforward
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberFinitePushforwardStatement
import Theorems.hex_d3.hex_a9.Thm_GlobalTheory_ProjFin_interNumOn_eq_residueDegree_mul
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (κ : Type) [Field κ] (Z Z' : Scheme.{0}) [IsIntegral Z] [IsIntegral Z'] [Algebra κ Γ(Z, ⊤)] (f : Z' ⟶ Z) [IsFinite f], IsProjOver (strHom κ Z) → topologicalKrullDim Z = 1 → f (genericPoint Z') = genericPoint Z → ∀ N : LB Z, N.IsLB → interNumOn κ f ![N] = (f.residueDegree (genericPoint Z') : ℤ) * interNum κ (structureModule Z) ![N] := by
  first | exact @GlobalTheory.ProjFin.interNumOn_eq_residueDegree_mul | exact GlobalTheory.ProjFin.interNumOn_eq_residueDegree_mul | (intros; apply GlobalTheory.ProjFin.interNumOn_eq_residueDegree_mul <;> assumption)
end _root_.GlobalTheory.T
