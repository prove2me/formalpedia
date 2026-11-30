-- Prove2me | solution 1 for GlobalTheory.LBGerm.mem_secOn_of_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:29:35.885976+00:00
-- url     : https://prove2.me/submissions/0409aa79-4667-419d-9134-0e16522102b6

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y Y' Z : Scheme.{0}}
open GlobalTheory.LBGerm
namespace GlobalTheory.LBGerm
theorem _root_.solution {M : LB X} {V : X.Opens} (t : ∀ i, Γ(X, V ⊓ M.U i))
    (h : ∀ (y : X) i j, y ∈ V → y ∈ M.U i → y ∈ M.U j →
      gs (𝟙 X) y _ (t i) = (gm (𝟙 X) y (M.U i ⊓ M.U j) (M.g i j)).val * gs (𝟙 X) y _ (t j)) :
    t ∈ secOn M V := fun i j => fn_ext fun y hy => by
  rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_res _ y _ hy, gs_res _ y _ hy,
    gs_unit (𝟙 X) y (M.U i ⊓ M.U j) ⟨hy.1.2, hy.2⟩]
  exact h y i j hy.1.1 hy.1.2 hy.2
end GlobalTheory.LBGerm
