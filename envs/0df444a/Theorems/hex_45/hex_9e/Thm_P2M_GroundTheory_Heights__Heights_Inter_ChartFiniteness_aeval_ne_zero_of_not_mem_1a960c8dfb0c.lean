-- Prove2me | Theorems.hex_45.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_Inter_ChartFiniteness_aeval_ne_zero_of_not_mem_1a960c8dfb0c
-- name    : P2M_GroundTheory_Heights__Heights_Inter_ChartFiniteness_aeval_ne_zero_of_not_mem_1a960c8dfb0c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:29:39.051466+00:00
-- url     : https://prove2.me/theorems/459e1715-e992-50f2-847a-c7411a2f38b3
-- title:
--   P2 M Ground Theory Heights  Heights Inter Chart Finiteness aeval ne zero of not mem 1a960c8dfb0c: P2 M Ground Theory Heights  Heights Inter Chart Finiteness aeval ne zero of not mem 1a960c8dfb0c
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Chart Finiteness aeval ne zero of not mem 1a960c8dfb0c construction uses the P2 M Ground Theory Heights  Heights Inter Chart Finiteness aeval ne zero of not mem 1a960c8dfb0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/AevalNeZeroOfNotMem.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/AevalNeZeroOfNotMem.lean#L34-L36

import Mathlib
import Definitions.hex_96.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsMoreRest
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_21.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AevalNeZeroOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.Inter.ChartFiniteness
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {v : (Σ k, ι k) → (Σ k', ι' k')} {P' : Ideal (MRing ι')}
omit [Fintype K] [∀ k, Fintype (ι k)] [Fintype K'] [∀ k, Fintype (ι' k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_ChartFiniteness_aeval_ne_zero_of_not_mem_1a960c8dfb0c (G : GenFibre v P') {f : MRing ι} (hf : f ∉ imageZ v P') : aeval G.x f ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«ChartFiniteness».«aeval_ne_zero_of_not_mem» := P2M_GroundTheory_Heights__Heights_Inter_ChartFiniteness_aeval_ne_zero_of_not_mem_1a960c8dfb0c
