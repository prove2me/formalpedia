-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.wt_mAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:29:50.240685+00:00
-- url     : https://prove2.me/submissions/194c2f27-b63a-49c6-82ac-530db8e7d96f

import Mathlib
import Definitions.hex_52.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceComplexPointsOfProjVariety
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Theorems.hex_d2.hex_e4.Thm_GlobalTheory_ProjVar_Var_mAdd_h

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V leviV)
open MeasureTheory
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.CxPts
open scoped ContDiff
open GlobalTheory GlobalTheory.ProjVar GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] {Y : Var F} {σ : F →+* ℂ} {Δ Δ' : Y.Dv} {g g' : Y.Fnˣ}
  {y : Y.pts σ} {f f' : Y.FnC σ}
open Met
variable {m : Met Y σ Δ} {m' : Met Y σ Δ'}
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution (hy : y ∈ m.posSet) (hy' : y ∈ m'.posSet) (hg : y ∈ eqnSet σ Δ g)
    (hg' : y ∈ eqnSet σ Δ' g') : (mAdd Y σ Δ Δ' m m').wt (g * g') y = m.wt g y + m'.wt g' y := by
  rw [wt, mAdd_h hg hg', Real.log_mul ((mem_posSet_iff hg).1 hy).ne' ((mem_posSet_iff hg').1 hy').ne',
    neg_add, wt, wt]
end GlobalTheory.ProjVar.Var
