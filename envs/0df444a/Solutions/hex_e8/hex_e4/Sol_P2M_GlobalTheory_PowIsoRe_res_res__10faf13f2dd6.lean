-- Prove2me | solution 1 for P2M_GlobalTheory_PowIsoRe_res_res__10faf13f2dd6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:16:59.467287+00:00
-- url     : https://prove2.me/submissions/5d2dfeac-720e-4c8c-9e50-32c3a7fe94a8

import Mathlib
import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_d6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundlePowerIsoReindexedCharts
import Theorems.hex_2f.hex_59.Thm_GlobalTheory_PowIsoRe_res_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
open GlobalTheory GlobalTheory.PowIsoRe
namespace GlobalTheory.PowIsoRe
theorem _root_.solution {X : Scheme.{0}} {U V V' W : X.Opens} (x : Γ(X, U)ˣ) (e1 : W ≤ V) (e2 : V ≤ U)
    (e3 : W ≤ V') (e4 : V' ≤ U) : res e1 (res e2 x) = res e3 (res e4 x) := by
  rw [res_res, res_res]
end GlobalTheory.PowIsoRe
