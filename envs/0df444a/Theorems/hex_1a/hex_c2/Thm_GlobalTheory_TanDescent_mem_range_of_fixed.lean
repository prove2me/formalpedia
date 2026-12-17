-- Prove2me | Theorems.hex_1a.hex_c2.Thm_GlobalTheory_TanDescent_mem_range_of_fixed
-- name    : GlobalTheory.TanDescent.mem_range_of_fixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:54:16.36781+00:00
-- url     : https://prove2.me/theorems/1ac2e624-f702-5ab4-8f6c-896f21bc2137
-- title:
--   Tan Descent: mem range of fixed
-- statement:
--   The Tan Descent construction uses the mem range of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorsChartIndependence.lean#L82-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorsChartIndependence.lean#L82-L97

import Mathlib
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Definitions.hex_f3.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsChartIndependence
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_37.hex_7e.Thm_GlobalTheory_CompRat_FixedConst_mem_range_of_fixed
import Theorems.hex_f0.hex_69.Thm_GlobalTheory_QuadraticEtale_mem_range_of_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.ShFam.Pad AlgebraicGeometry CategoryTheory
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TanDescent

theorem GlobalTheory.TanDescent.mem_range_of_fixed {K : Type} [Field K] (ι : K →+* GlobalTheory.ShFam.Pad.Qb) (a : GlobalTheory.ShFam.Pad.Qb)
    (h : ∀ σ : GlobalTheory.ShFam.Pad.Qb →+* GlobalTheory.ShFam.Pad.Qb, (∀ k, σ (ι k) = ι k) → σ a = a) : a ∈ Set.range ι := by sorry
