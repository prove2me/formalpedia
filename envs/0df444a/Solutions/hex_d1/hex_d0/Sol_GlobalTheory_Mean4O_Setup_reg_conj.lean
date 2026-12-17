-- Prove2me | solution 1 for GlobalTheory.Mean4O.Setup.reg_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:48:49.73905+00:00
-- url     : https://prove2.me/submissions/a87eb217-9c06-4ce0-bf3c-e2c7e317d788

import Mathlib
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_2a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqConjugateOfIsConjMap
import Definitions.hex_b4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RhoCompConj
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_2d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMetricConjugationInvariant
import Theorems.hex_0a.hex_af.Thm_GlobalTheory_RegConj_reg_conj_of
import Theorems.hex_05.hex_ee.Thm_GlobalTheory_Mean4O_Setup_CoreWith_reg_eq
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
open Filter Topology GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mean4O.Setup
theorem _root_.solution : ∀ (D : D7) (O : Setup D), O.Core → ∀ (c : O.s.Comp) (σ σ' : D.what₂.LL →+* ℂ)
    (u : D.what₂.Tau → Fin O.N → ℝ) (t : ℝ) (y : Pts (O.var c) σ) (y' : Pts (O.var c) σ'),
    y'.1 = spMap (starRingEnd ℂ) ≫ y.1 → O.met.reg c σ' u t y' = O.met.reg c σ u t y := by
  intro D O hO c σ σ' u t y y' hy
  obtain ⟨x, P, h⟩ := hO
  rw [h.reg_eq]
  exact GlobalTheory.RegConj.reg_conj_of P c u t hy
end GlobalTheory.Mean4O.Setup
