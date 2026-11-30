-- Prove2me | Theorems.hex_00.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_graphMap_rename_inlV_062464da3d70
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_graphMap_rename_inlV_062464da3d70
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:19:04.942298+00:00
-- url     : https://prove2.me/theorems/008bd5ed-3c00-592d-b5de-71f934717f88
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio graph Map rename inl V 062464da3d70: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio graph Map ren
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio graph Map rename inl V 062464da3d70 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio graph Map rename inl V 062464da3d70 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphFibreRatio.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphFibreRatio.lean#L67-L76

import Mathlib
import Definitions.hex_52.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphFibreRatio
import Definitions.hex_cb.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockGraphFibreRatio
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockGraphFibreRatio
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_graphMap_rename_inlV_062464da3d70 (P : Ideal (MRing ι)) (g : (Σ k, ι₂ k) → MRing ι) (f : MRing ι) :
    graphMap P g (rename (inlV (ι₂ := ι₂)) f) = C (Ideal.Quotient.mk P f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockGraphFibreRatio».«graphMap_rename_inlV» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_graphMap_rename_inlV_062464da3d70
