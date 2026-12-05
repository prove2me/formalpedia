-- Prove2me | Theorems.hex_28.hex_6f.Thm_GlobalTheory_ChernMeas_measurable_curv
-- name    : GlobalTheory.ChernMeas.measurable_curv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T22:57:45.493834+00:00
-- url     : https://prove2.me/theorems/286f4316-7095-508c-b83c-0a402dc8114d
-- title:
--   Chern Meas: measurable curv
-- statement:
--   The Chern Meas construction uses the measurable curv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeasurableChernPolyTopDensity.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeasurableChernPolyTopDensity.lean#L51-L56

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

theorem GlobalTheory.ChernMeas.measurable_curv {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (G : V n → Matrix r r ℂ) (ξ η : V n) (i j : r) :
    Measurable fun v => curv G v ξ η i j := by sorry
