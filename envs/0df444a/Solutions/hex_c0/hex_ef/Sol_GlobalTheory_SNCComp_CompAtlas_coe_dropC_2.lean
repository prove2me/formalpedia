-- Prove2me | solution 2 for GlobalTheory.SNCComp.CompAtlas.coe_dropC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:05:19.675615+00:00
-- url     : https://prove2.me/submissions/5f462ef2-38a4-40c7-b3d4-908a5018bc73

import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_97.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentHolomorphicAtlas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open scoped ENNReal
open GlobalTheory GlobalTheory.SNCComp GlobalTheory.SNCComp.CompAtlas
open Set Topology Filter
noncomputable section
open scoped Classical
theorem solution {n : ℕ} (a : Fin (n + 1)) :
    (dropC a : (Fin (n + 1) → ℂ) → (Fin n → ℂ)) = fun p b => p (a.succAbove b) := by 
  rfl
