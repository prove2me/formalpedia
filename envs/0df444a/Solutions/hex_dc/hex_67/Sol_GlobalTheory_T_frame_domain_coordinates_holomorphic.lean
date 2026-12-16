-- Prove2me | solution 1 for GlobalTheory.T.frame_domain_coordinates_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:40:40.636941+00:00
-- url     : https://prove2.me/submissions/8c796708-87ce-4044-bace-d2269e94c987

import Mathlib
import Definitions.hex_f9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameDomainCoordinatesHolomorphic
import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_85.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameDomainCoordinatesHolomorphicStatement
import Theorems.hex_f6.hex_8f.Thm_GlobalTheory_ShFam_exists_holo_frame
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp), ∃ f : Pt D.what₂.Tau j (N - j) → (s.fd k).dom, (∀ z ∈ DomI D.what₂.Tau j (N - j), s.zOf L k (f z) = z ∧ ∀ τ, coW (s.fd k) s.j_le (f z).1 τ = 1 ∧ coOm (s.fd k) s.j_le (f z).1 τ = 1) ∧ ∀ τ a b, DifferentiableOn ℂ (fun v => ReciprocityTheory.ChartRestriction.G.FD.mat (f (unflat v)).1 τ a b) (DomFlat D.what₂.Tau j (N - j)) := by
  first | exact @GlobalTheory.ShFam.exists_holo_frame | exact GlobalTheory.ShFam.exists_holo_frame | (intros; apply GlobalTheory.ShFam.exists_holo_frame <;> assumption)
end _root_.GlobalTheory.T
