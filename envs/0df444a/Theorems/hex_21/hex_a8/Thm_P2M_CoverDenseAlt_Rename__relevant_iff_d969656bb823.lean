-- Prove2me | Theorems.hex_21.hex_a8.Thm_P2M_CoverDenseAlt_Rename__relevant_iff_d969656bb823
-- name    : P2M_CoverDenseAlt_Rename__relevant_iff_d969656bb823
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:48:24.949995+00:00
-- url     : https://prove2.me/theorems/21a8681f-0f85-50ad-9a78-90c2dfa02398
-- title:
--   P2 M Cover Dense Alt Rename  relevant iff d969656bb823: P2 M Cover Dense Alt Rename  relevant iff d969656bb823
-- statement:
--   The P2 M Cover Dense Alt Rename  relevant iff d969656bb823 construction uses the P2 M Cover Dense Alt Rename  relevant iff d969656bb823 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L37-L43

import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_HeightRecRFull
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Rename₂
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights
variable {K : Type} [Fintype K] {ι ι' : K → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
  (e : ∀ k, ι k ≃ ι' k)
omit [Fintype K] [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]

theorem P2M_CoverDenseAlt_Rename__relevant_iff_d969656bb823 (V : Ideal (MRing ι)) : IsRelevant (V.map (ren e)) ↔ IsRelevant V := by sorry

alias «CoverDenseAlt».«Rename₂».«relevant_iff» := P2M_CoverDenseAlt_Rename__relevant_iff_d969656bb823
