-- Prove2me | solution 1 for P2M_GlobalTheory_LocM_At_htToMdl___4a05c195daca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T10:50:30.908653+00:00
-- url     : https://prove2.me/submissions/96cec714-72f8-4210-93c2-b5fb23f3708e

import Mathlib
import Definitions.hex_89.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsGrpPullbackAbVarModel
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PairVEqZeroOfMemLieSpan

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
open CategoryTheory Limits AlgebraicGeometry NumberField
open scoped TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.ShFam Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
open GlobalTheory.LocM.At
variable (ct : At S κ p)
namespace GlobalTheory.LocM.At
theorem _root_.solution {Z : ct.Mdl} (y : ct.Pt Z) : letI : Fact p.Prime := ⟨ct.hp⟩
    ct.htToMdl y ≫ Z.tMap.φ = htToModel (ct.dat y) := Z.tMap.cart.1.lift_fst _ _ _
end GlobalTheory.LocM.At
