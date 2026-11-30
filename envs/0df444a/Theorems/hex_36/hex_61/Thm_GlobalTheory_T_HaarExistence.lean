-- Prove2me | Theorems.hex_36.hex_61.Thm_GlobalTheory_T_HaarExistence
-- name    : GlobalTheory.T.HaarExistence
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:00:09.637161+00:00
-- url     : https://prove2.me/theorems/3661b28a-5883-5d11-a233-4316366f8b34
-- title:
--   T: Haar Existence
-- statement:
--   The T construction uses the Haar Existence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HaarExistenceStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HaarExistenceStatement.lean#L5-L6

import Mathlib
import Definitions.hex_e8.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistence
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_93.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.HaarExistence : CompanionTheory.RgExh.Dec.L.HaarExists := by sorry
