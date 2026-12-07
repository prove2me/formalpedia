-- Prove2me | solution 1 for GlobalTheory.T.universal_torsion_hermitian_function
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T19:39:51.708916+00:00
-- url     : https://prove2.me/submissions/846da4a7-5a3b-4490-a432-81bc95aa77ad

import Mathlib
import Definitions.hex_ca.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalTorsionHermitianFunction
import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_43.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalTorsionHermitianFunctionStatement
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_UnivTorsion_univTorsion_hermFun


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.BismutKoehlerTorsion → Naturality → ∀ g : ℕ, ∃ F : symMat g → symMat g → Ext (1 + 1), IsHermFun g F ∧ ∀ s ∈ siegel g, ∀ (v : symMat g) (T : Ext (1 + 1)), IsUnivTorsion g s v T ↔ T = F s v := by
  first | exact @GlobalTheory.UnivTorsion.univTorsion_hermFun | exact GlobalTheory.UnivTorsion.univTorsion_hermFun | (intros; apply GlobalTheory.UnivTorsion.univTorsion_hermFun <;> assumption)
end _root_.GlobalTheory.T
