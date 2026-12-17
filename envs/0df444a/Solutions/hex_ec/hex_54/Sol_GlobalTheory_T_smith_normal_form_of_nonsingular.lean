-- Prove2me | solution 1 for GlobalTheory.T.smith_normal_form_of_nonsingular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:06:46.400246+00:00
-- url     : https://prove2.me/submissions/61d78b8b-cdab-4ba0-b1e4-58d1b46cf1b7

import Mathlib
import Definitions.hex_5e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmithNormalFormOfNonsingular
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_e7.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmithNormalFormOfNonsingularStatement
import Theorems.hex_8e.hex_7c.Thm_GlobalTheory_LatChain_smith_of_det_ne_zero
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (N : ℕ) (A : Matrix (Fin N) (Fin N) R), A.det ≠ 0 → ∃ (u v u' v' : Matrix (Fin N) (Fin N) R) (g : Fin N → R), u * v = 1 ∧ u' * v' = 1 ∧ A = u * Matrix.diagonal g * u' := by
  first | exact @GlobalTheory.LatChain.smith_of_det_ne_zero | exact GlobalTheory.LatChain.smith_of_det_ne_zero | (intros; apply GlobalTheory.LatChain.smith_of_det_ne_zero <;> assumption)
end _root_.GlobalTheory.T
