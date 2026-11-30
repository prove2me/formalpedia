-- Prove2me | Theorems.hex_2c.hex_73.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_eval_mConeMap_1f618d00c26d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_eval_mConeMap_1f618d00c26d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:20:54.662707+00:00
-- url     : https://prove2.me/theorems/2c73dfb9-4fe6-4d26-950b-70721ea66978
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio eval m Cone Map 1f618d00c26d: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio eval m Cone Map 1f61
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio eval m Cone Map 1f618d00c26d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio eval m Cone Map 1f618d00c26d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphFibreRatio.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphFibreRatio.lean#L19-L26

import Mathlib
import Definitions.hex_52.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphFibreRatio
import Definitions.hex_cb.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockGraphFibreRatio
import Theorems.hex_0d.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_eval_mConeMap_98a0bb99d678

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_eval_mConeMap_1f618d00c26d {Ω : Type} [Field Ω] (v : (Σ k, ι k) → Ω) (s : K → Ω) (f : MRing ι) :
    eval s (mConeMap v f) = aeval (fun p => s p.1 * v p) f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockGraphFibreRatio».«eval_mConeMap» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_eval_mConeMap_1f618d00c26d
