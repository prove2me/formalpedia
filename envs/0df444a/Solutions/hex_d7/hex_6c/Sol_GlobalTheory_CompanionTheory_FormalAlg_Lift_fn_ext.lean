-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.fn_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:39:12.009562+00:00
-- url     : https://prove2.me/submissions/4ad7ac4c-c2ed-4932-a7ff-c3ba76450360

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
import Theorems.hex_ed.hex_00.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_le_iSup_inf_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {X : Scheme.{0}} {N : LB X}
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution (hN : N.IsLB) {W : X.Opens} {g g' : Γ(X, W)}
    (h : ∀ i, rs X (inf_le_left : W ⊓ N.U i ≤ W) g = rs X inf_le_left g') : g = g' :=
  TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun i => W ⊓ N.U i) W (fun i => homOfLE inf_le_left)
    (le_iSup_inf_chart hN W) g g' h
end GlobalTheory.CompanionTheory.FormalAlg.Lift
