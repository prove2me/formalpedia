-- Prove2me | Theorems.hex_41.hex_8f.Thm_GlobalTheory_GenFrame_detPoly_ne_zero
-- name    : GlobalTheory.GenFrame.detPoly_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:14:41.19648+00:00
-- url     : https://prove2.me/theorems/418f4187-d008-5719-b18c-98af8ba292b2
-- title:
--   Gen Frame: det Poly ne zero
-- statement:
--   The Gen Frame construction uses the det Poly ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGenericFrameTranscendentalSpecialisingTwo.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGenericFrameTranscendentalSpecialisingTwo.lean#L40-L44

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_1b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGenericFrameTranscendentalSpecialisingTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenFrame
open Matrix ReciprocityTheory.ChartRestriction.G.PullbackSections

theorem GlobalTheory.GenFrame.detPoly_ne_zero {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : detPoly A ≠ 0 := by sorry
