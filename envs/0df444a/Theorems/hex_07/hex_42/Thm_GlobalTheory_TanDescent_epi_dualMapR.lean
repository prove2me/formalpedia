-- Prove2me | Theorems.hex_07.hex_42.Thm_GlobalTheory_TanDescent_epi_dualMapR
-- name    : GlobalTheory.TanDescent.epi_dualMapR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:40:47.095497+00:00
-- url     : https://prove2.me/theorems/0742a7e8-aca2-5278-a45a-01d780ce2fb2
-- title:
--   Tan Descent: epi dual Map R
-- statement:
--   The Tan Descent construction uses the epi dual Map R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorsChartIndependence.lean#L62-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorsChartIndependence.lean#L62-L72

import Mathlib
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Definitions.hex_f3.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsChartIndependence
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

theorem GlobalTheory.TanDescent.epi_dualMapR {K L : Type} [Field K] [Field L] (φ : K →+* L) : Epi (spMap (dualMapR φ)) := by sorry
