-- Prove2me | solution 1 for GlobalTheory.T.triangular_modulus_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:13:24.934837+00:00
-- url     : https://prove2.me/submissions/ba786c18-173c-4712-a2d4-e7fa7f267930

import Mathlib
import Definitions.hex_26.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularModulusInverse
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_b0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularModulusInverseStatement
import Theorems.hex_b6.hex_69.Thm_GlobalTheory_LatChain_triMod_inv
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
theorem _root_.solution : ∀ (K : Type) [Field K] (N : ℕ) (R : Subring K) (h b : K) (A : Matrix (Fin N) (Fin N) K) (d : Fin N → K), Small R h → b ∈ R → A.det ≠ 0 → b • A⁻¹ ∈ R.matrix → TriMod R (h * b * b) A d → (∀ i, d i ≠ 0) ∧ TriMod R h A⁻¹ fun i => (d i)⁻¹ := by
  first | exact @GlobalTheory.LatChain.triMod_inv | exact GlobalTheory.LatChain.triMod_inv | (intros; apply GlobalTheory.LatChain.triMod_inv <;> assumption)
end _root_.GlobalTheory.T
