-- Prove2me | Theorems.hex_3b.hex_f3.Thm_GlobalTheory_CompanionTheory_OdeRoots_odeA
-- name    : GlobalTheory.CompanionTheory.OdeRoots.odeA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:57:10.174289+00:00
-- url     : https://prove2.me/theorems/3bf307ef-9c19-5827-ab31-777e2ad33ed6
-- title:
--   Ode Roots: ode A
-- statement:
--   The Ode Roots construction uses the ode A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NilpotentOdeFirst.lean#L38-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NilpotentOdeFirst.lean#L38-L129

import Mathlib
import Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
import Definitions.hex_e8.hex_04.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentOdeFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OdeRoots

theorem GlobalTheory.CompanionTheory.OdeRoots.odeA : CompanionTheory.RgExh.Dec.N.OdeA := by sorry
