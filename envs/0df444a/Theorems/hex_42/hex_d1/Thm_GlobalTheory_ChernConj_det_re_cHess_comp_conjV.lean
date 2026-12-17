-- Prove2me | Theorems.hex_42.hex_d1.Thm_GlobalTheory_ChernConj_det_re_cHess_comp_conjV
-- name    : GlobalTheory.ChernConj.det_re_cHess_comp_conjV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:56:49.441486+00:00
-- url     : https://prove2.me/theorems/42d1241b-e201-5e0e-8a50-0067aeded19e
-- title:
--   Chern Conj: det re c Hess comp conj V
-- statement:
--   The Chern Conj construction uses the det re c Hess comp conj V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChIntInvariantUnderConjugation.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChIntInvariantUnderConjugation.lean#L37-L43

import Mathlib
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_12.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSmoothOnPreimageCharts
import Definitions.hex_fc.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChIntInvariantUnderConjugation
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.ConjChart GlobalTheory.ShFam
open ReciprocityTheory.L2DbarEstimates (V cHess wd wdb)
open scoped ENNReal
open GlobalTheory GlobalTheory.ChernConj

theorem GlobalTheory.ChernConj.det_re_cHess_comp_conjV (n : ℕ) (g : V n → ℝ) (y : V n) :
    (cHess n ((fun v => (g v : ℂ)) ∘ conjV n) y).det.re =
      (cHess n (fun v => (g v : ℂ)) (conjV n y)).det.re := by sorry
