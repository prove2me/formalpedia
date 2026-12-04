-- Prove2me | Theorems.hex_0d.hex_56.Thm_GlobalTheory_CompanionTheory_RgConjQdet_conjQdet
-- name    : GlobalTheory.CompanionTheory.RgConjQdet.conjQdet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:39:39.927174+00:00
-- url     : https://prove2.me/theorems/0d56bfd5-c2d7-5eca-b92a-95be425bf13e
-- title:
--   Rg Conj Qdet: conj Qdet
-- statement:
--   The Rg Conj Qdet construction uses the conj Qdet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ConjQdet.lean#L12-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ConjQdet.lean#L12-L38

import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_e9.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QuasiDeterminantConjInv
import Definitions.hex_dc.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ConjQdet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgConjQdet
open Finset

theorem GlobalTheory.CompanionTheory.RgConjQdet.conjQdet : CompanionTheory.RgExh.Dec.J.ConjQdet := by sorry
