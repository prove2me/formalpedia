-- Prove2me | Theorems.hex_47.hex_fa.Thm_P2M_CoverDenseAlt_Rename__sup_map_459082e4b8d5
-- name    : P2M_CoverDenseAlt_Rename__sup_map_459082e4b8d5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:47:37.84734+00:00
-- url     : https://prove2.me/theorems/47faf746-e9fe-53dd-8434-4da86e203990
-- title:
--   P2 M Cover Dense Alt Rename  sup map 459082e4b8d5: P2 M Cover Dense Alt Rename  sup map 459082e4b8d5
-- statement:
--   The P2 M Cover Dense Alt Rename  sup map 459082e4b8d5 construction uses the P2 M Cover Dense Alt Rename  sup map 459082e4b8d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L68-L70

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

theorem P2M_CoverDenseAlt_Rename__sup_map_459082e4b8d5 (V : Ideal (MRing ι)) (s : MRing ι) :
    V.map (ren e) ⊔ Ideal.span {ren e s} = (V ⊔ Ideal.span {s}).map (ren e) := by sorry

alias «CoverDenseAlt».«Rename₂».«sup_map» := P2M_CoverDenseAlt_Rename__sup_map_459082e4b8d5
