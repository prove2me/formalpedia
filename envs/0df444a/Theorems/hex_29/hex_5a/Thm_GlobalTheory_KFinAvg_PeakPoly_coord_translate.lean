-- Prove2me | Theorems.hex_29.hex_5a.Thm_GlobalTheory_KFinAvg_PeakPoly_coord_translate
-- name    : GlobalTheory.KFinAvg.PeakPoly.coord_translate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:44:22.376828+00:00
-- url     : https://prove2.me/theorems/295a3c31-9160-5aa9-8e67-8dcc102e28c0
-- title:
--   Peak Poly: coord translate
-- statement:
--   The Peak Poly construction uses the coord translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryRealTraceBumpPowFiniteTranslationStablePo.lean#L26-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryRealTraceBumpPowFiniteTranslationStablePo.lean#L26-L47

import Definitions.hex_93.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactKH
import Definitions.hex_0c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRealTraceBumpPowFiniteTranslationStablePo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.KFinAvg GlobalTheory.KFinAvg.PeakPoly

theorem GlobalTheory.KFinAvg.PeakPoly.coord_translate (n : ℕ) (a : Matrix (Fin n) (Fin n) ℂ) (d : Option ((Fin n × Fin n) × Bool)) :
    ∃ T : Option ((Fin n × Fin n) × Bool) → ℂ, ∀ g, coord n d (a * g) = ∑ e, T e * coord n e g := by sorry
