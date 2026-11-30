-- Prove2me | solution 1 for GlobalTheory.AssocDescent.eq_of_gs_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:42:03.846684+00:00
-- url     : https://prove2.me/submissions/daa3c4ba-f7eb-4654-9e19-a102cfe2093e

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_2f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoOfAssociatedGermsFlat
import Theorems.hex_79.hex_1f.Thm_GlobalTheory_AssocDescent_gs_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AssocDescent
variable {X Y : Scheme.{0}}
namespace GlobalTheory.AssocDescent
theorem _root_.solution [IsIntegral X] (x : X) (U : X.Opens) (h : x ∈ U) {a b : Γ(X, U)}
    (e : gs (𝟙 X) x U a = gs (𝟙 X) x U b) : a = b := by
  rw [gs_id x U h, gs_id x U h] at e
  exact germ_injective_of_isIntegral X x h e
end GlobalTheory.AssocDescent
