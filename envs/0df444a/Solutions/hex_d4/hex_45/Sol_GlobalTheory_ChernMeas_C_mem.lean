-- Prove2me | solution 1 for GlobalTheory.ChernMeas.C_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:31:52.196885+00:00
-- url     : https://prove2.me/submissions/26c8c171-8115-47cf-aece-d600946c387b

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_4d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableChernPolyTopDensity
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
open MvPolynomial GlobalTheory GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.ChernMeas
theorem solution {X σ : Type} [MeasurableSpace X] {f : X → ℂ} (hf : Measurable f) :
    (fun x => (C (f x) : MvPolynomial σ ℂ)) ∈ measPoly X σ := by
  classical
  intro d
  simp only [coeff_C]
  split_ifs
  · exact hf
  · exact measurable_const
