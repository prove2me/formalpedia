-- Prove2me | solution 1 for GlobalTheory.LocM.Bdy.mem_range_of_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:46:08.378499+00:00
-- url     : https://prove2.me/submissions/77e78086-647b-4d72-aef7-9520ec8af280

import Mathlib
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_60.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRangeOfCls
import Theorems.hex_68.hex_8b.Thm_GlobalTheory_LocM_Bdy_cls_eq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Bdy
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
variable (Dg : DegData R (maximalIdeal R))
variable {Dg}
omit [IsLocalRing R]
namespace GlobalTheory.LocM.Bdy
theorem _root_.solution {x : (FractionRing R)ˣ} {r : R} (hr : r ≠ 0) (h : (x : Cls R) = toK r hr) :
    (x : FractionRing R) ∈ (algebraMap R (FractionRing R)).range := by
  obtain ⟨u, hu⟩ := cls_eq_iff.1 h.symm
  exact ⟨r * u, (map_mul _ _ _).trans hu⟩
end GlobalTheory.LocM.Bdy
