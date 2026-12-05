-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.Model.nrm_ofBasis_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:18:19.392205+00:00
-- url     : https://prove2.me/submissions/d0264fe2-8223-457d-9cf8-6ee20eac90cd

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDataOfPositivity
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory
open GlobalTheory GlobalTheory.HilbertSamuel GlobalTheory.HilbertSamuel.Model
variable {F : Type} [Field F] [NumberField F] (G : Geo F)
variable {T : ℕ} (hT : G.D + 1 ≤ T) (β J : ℝ) (hβ : 1 ≤ β)
omit [NumberField F]
theorem solution {V n : Type} [AddCommGroup V] [Module F V] [Fintype n] [DecidableEq n]
    (b : Module.Basis n F V) (σ : F →+* ℂ) (x : V) :
    (ofBasis b).nrm σ x = Real.sqrt (∑ i, ‖σ (b.repr x i)‖ ^ 2) := by
  simp [HermFam.nrm, ofBasis, ofGram, ofCoords, basisCoords, dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
