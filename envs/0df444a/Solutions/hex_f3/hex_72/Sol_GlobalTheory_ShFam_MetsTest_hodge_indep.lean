-- Prove2me | solution 1 for GlobalTheory.ShFam.MetsTest.hodge_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:08:37.053739+00:00
-- url     : https://prove2.me/submissions/05e441dd-0433-4b73-b58d-25a25fc7fa5e

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
import Definitions.hex_6c.hex_52.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TendstoCutWt
import Theorems.hex_db.hex_a2.Thm_GlobalTheory_ShFam_FinalTheorems_exists_isHodgeFrame_iff
import Theorems.hex_b5.hex_4f.Thm_GlobalTheory_ShFam_ToroidalCompactificationData_hodge_gram
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram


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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.ShFam.Pad GlobalTheory.ShFam ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TrueGeo
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.MetsTest
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (x : ToroidalCompactificationData s)
  {σ σ' : κ.c.F →+* ℂ} {y : CxPts (genStr s.T.Z) σ}
namespace GlobalTheory.ShFam.MetsTest
theorem _root_.solution (x' : ToroidalCompactificationData s) (hy : ¬ LiesIn y (genBd s.T.Z)) (g : EigFrame s.T.Z σ (y.1 ≫ genι s.T.Z))
    (τ : D.host.E →+* ℂ) : (x.hodge σ).gram y g τ = (x'.hodge σ).gram y g τ := by
  obtain ⟨f, hf⟩ := FinalTheorems.exists_isHodgeFrame_iff.2 hy
  rw [x.hodge_gram hf, x'.hodge_gram hf]
end GlobalTheory.ShFam.MetsTest
