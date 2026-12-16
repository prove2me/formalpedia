-- Prove2me | solution 1 for GlobalTheory.ShFam.FinalTheorems.zOf_frameOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:07:32.531367+00:00
-- url     : https://prove2.me/submissions/ba3cd450-fabd-44be-a712-ea9985d0a9ad

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_9e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMoebZero
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtEqOfPtOfFrameEq
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Theorems.hex_82.hex_83.Thm_GlobalTheory_ShFam_FinalTheorems_p0_eq
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_87.hex_7d.Thm_GlobalTheory_TrueCx_FrameOnto_frame_onto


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ShFam
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A}
open GlobalTheory.ShFam.FinalTheorems
variable (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp)
namespace GlobalTheory.ShFam.FinalTheorems
theorem _root_.solution {z : Pt D.what₂.Tau j (N - j)} (hz : z ∈ DomI D.what₂.Tau j (N - j)) :
    s.zOf L k (s.frameOver L k z) = z := by
  have h : ∃ f, s.zOf L k f = z := by
    obtain ⟨f, hf, e⟩ := FrameOnto.frame_onto _ N j (s.fd k) s.j_le _ (s.lab L k) (s.p0_eq k) z hz
    exact ⟨⟨f, hf⟩, e⟩
  rw [frameOver, dif_pos h]
  exact h.choose_spec
end GlobalTheory.ShFam.FinalTheorems
