-- Prove2me | Theorems.hex_19.hex_e3.Thm_GlobalTheory_T_gram_smooth_of_holomorphic_frames
-- name    : GlobalTheory.T.gram_smooth_of_holomorphic_frames
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:46:38.868265+00:00
-- url     : https://prove2.me/theorems/19e39e23-bf9a-5fe0-b87e-83ac32d9733b
-- title:
--   T: gram smooth of holomorphic frames
-- statement:
--   The T construction uses the gram smooth of holomorphic frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramSmoothOfHolomorphicFramesStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramSmoothOfHolomorphicFramesStatement.lean#L11-L12

import Mathlib
import Definitions.hex_43.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramSmoothOfHolomorphicFrames
import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_c7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramSmoothOfHolomorphicFramesStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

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

theorem GlobalTheory.T.gram_smooth_of_holomorphic_frames : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp) (x : ToroidalCompactificationData s) (m : ℕ) (B : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → (s.fd k).dom), IsOpen B → (∀ τ a b, DifferentiableOn ℂ (fun v => ReciprocityTheory.ChartRestriction.G.FD.mat (f v).1 τ a b) B) → ∀ τ a b, ContDiffOn ℝ ∞ (fun v => x.gram (s.framePt k (f v)) (s.lieFrame k (f v)) τ a b) B := by sorry
