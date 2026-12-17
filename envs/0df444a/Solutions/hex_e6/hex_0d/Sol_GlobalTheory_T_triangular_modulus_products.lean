-- Prove2me | solution 1 for GlobalTheory.T.triangular_modulus_products
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:13:34.595435+00:00
-- url     : https://prove2.me/submissions/32d11c88-2e8a-4a2b-a627-7d4f8cf64ca3

import Mathlib
import Definitions.hex_16.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularModulusProducts
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_32.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularModulusProductsStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f9.hex_13.Thm_GlobalTheory_LatChain_triMod_mul_triMod
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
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
theorem _root_.solution : ∀ (K : Type) [Field K] (N : ℕ) (R : Subring K) (h b : K) (A A' : Matrix (Fin N) (Fin N) K) (d d' : Fin N → K), h ∈ R → b ∈ R → (b • A ∈ R.matrix → b • A' ∈ R.matrix → TriMod R (h * b) A d → TriMod R (h * b) A' d' → TriMod R h (A * A') fun i => d i * d' i) ∧ ∀ B B' : Matrix (Fin N) (Fin N) K, B.BlockTriangular id → B'.BlockTriangular id → B ∈ R.matrix → b • B' ∈ R.matrix → TriMod R (h * b) A d → TriMod R h (B * A * B') fun i => B i i * d i * B' i i := by
  first | exact @GlobalTheory.LatChain.triMod_mul_triMod | exact GlobalTheory.LatChain.triMod_mul_triMod | (intros; apply GlobalTheory.LatChain.triMod_mul_triMod <;> assumption)
end _root_.GlobalTheory.T
