-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.nvl_ofSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:39:27.780445+00:00
-- url     : https://prove2.me/submissions/84cf9266-4a2f-4af6-bb38-572ccd19e4f1

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
import Theorems.hex_9a.hex_2e.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_basicOpen_rs_eq_inf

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
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution {X : Scheme.{0}} {M : LB X} (s : LB.Sec M) (V : X.Opens) :
    nvl (GlobalTheory.LB.ofSec s V : SecOn M V) = V ⊓ nonzeroLocus s := by
  rw [nonzeroLocus, inf_iSup_eq]
  refine iSup_congr fun i => ?_
  show X.basicOpen (rs X (inf_le_right : V ⊓ M.U i ≤ M.U i) (s.f i)) = _
  rw [basicOpen_rs_eq_inf, inf_assoc, inf_eq_right.2 (X.basicOpen_le (s.f i))]
end GlobalTheory.CompanionTheory.FormalAlg.Lift
